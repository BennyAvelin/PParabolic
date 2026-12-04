/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphCarrier
public import PParabolic.FunctionSpaces.Sobolev.Periodic.MetricHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pi

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem integral_periodic_deriv_zero {ℓ : ℝ} (g : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hper : ∀ x, g (x + ℓ) = g x) :
    ∫ x in (0 : ℝ)..ℓ, deriv g x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
  · have h := hper 0
    simpa using congrArg (fun y : ℝ => y - g 0) h
  · intro x hx
    exact (hg.differentiable (by simp) x).hasDerivAt
  · exact (hg.continuous_deriv (by norm_num)).intervalIntegrable 0 ℓ

private def boxIoc (n : ℕ) (ℓ : ℝ) : Set (Space n) :=
  Set.univ.pi (fun _ : Fin n => Ioc 0 ℓ)

private def boxIcc (n : ℕ) (ℓ : ℝ) : Set (Space n) :=
  Set.univ.pi (fun _ : Fin n => Icc 0 ℓ)

private theorem boxIoc_subset_boxIcc {n : ℕ} {ℓ : ℝ} :
    boxIoc n ℓ ⊆ boxIcc n ℓ := by
  intro x hx i
  simp only [boxIoc, Set.mem_pi, Set.mem_univ, true_implies] at hx
  simp only [Set.mem_univ, true_implies]
  exact Ioc_subset_Icc_self (hx i)

private theorem integral_box_periodic_deriv_zero {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin n)
    (hper : ∀ x, g (Function.update x i (x i + ℓ)) = g x) :
    ∫ x in boxIoc n ℓ, fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : Space (m + 1) ≃ᵐ ℝ × Space m :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let B : Set (Space (m + 1)) := boxIoc (m + 1) ℓ
    let B' : Set (Space m) := boxIoc m ℓ
    let C : Set (Space m) := boxIcc m ℓ
    let A : Set (ℝ × Space m) := Ioc 0 ℓ ×ˢ B'
    let H : ℝ × Space m → ℝ := fun z => fderiv ℝ g (e.symm z) (PParabolic.FunctionSpaces.Internal.basisVec i)
    have heB : e '' B = A := by
      ext z
      rcases z with ⟨t, y⟩
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxEq : x = e.symm (t, y) := by simpa using congrArg e.symm hxe
        subst x
        simp only [B, boxIoc, Set.mem_pi, Set.mem_univ, true_implies] at hx
        have hs : e.symm (t, y) i = t := by
          change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y i = t
          simp
        have hrest (j : Fin m) : e.symm (t, y) (i.succAbove j) = y j := by
          change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y (i.succAbove j) = y j
          simp
        exact ⟨by simpa [hs] using hx i, fun j => by simpa [hrest j] using hx (i.succAbove j)⟩
      · rintro ⟨ht, hy⟩
        refine ⟨e.symm (t, y), ?_, e.apply_symm_apply _⟩
        simp only [B, boxIoc, Set.mem_pi, Set.mem_univ, true_implies]
        intro j
        rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, hji⟩
        · rw [hji]
          change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y i ∈ Ioc 0 ℓ
          simpa using ht
        · rw [hji]
          change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y (i.succAbove k) ∈ Ioc 0 ℓ
          simpa using hy k
    have heMP : MeasurePreserving e volume volume := by
      dsimp [e]
      exact volume_preserving_piFinSuccAbove _ i
    have hcontJoint : Continuous (fun z : Space (m + 1) × Space (m + 1) =>
        (fderiv ℝ g z.1) z.2) := hg.continuous_fderiv_apply (by norm_num)
    have hcont : Continuous (fun x => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      hcontJoint.comp (continuous_id.prodMk continuous_const)
    have heCont : Continuous (e.symm) := by
      apply continuous_pi
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, hji⟩
      · rw [hji]
        change Continuous (fun z : ℝ × Space m =>
          Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i z.1 z.2 i)
        simpa using continuous_fst
      · rw [hji]
        change Continuous (fun z : ℝ × Space m =>
          Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i z.1 z.2 (i.succAbove k))
        fun_prop
    have hcontH : Continuous H := by
      exact hcont.comp heCont
    have hcompactC : IsCompact C := by
      dsimp [C, boxIcc]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hcompactA : IsCompact (Icc 0 ℓ ×ˢ C) := isCompact_Icc.prod hcompactC
    have hcompactB : IsCompact (C ×ˢ Icc 0 ℓ) := hcompactC.prod isCompact_Icc
    have hintA : IntegrableOn H (Ioc 0 ℓ ×ˢ B') (volume.prod volume) := by
      have hcA : ContinuousOn H (Icc 0 ℓ ×ˢ C) := hcontH.continuousOn
      have hiA := hcA.integrableOn_compact (μ := volume.prod volume) hcompactA
      exact hiA.mono_set (Set.prod_mono Ioc_subset_Icc_self boxIoc_subset_boxIcc)
    have hcontSwap : Continuous (fun z : Space m × ℝ => H z.swap) := by fun_prop
    have hintB : IntegrableOn (fun z : Space m × ℝ => H z.swap)
        (B' ×ˢ Ioc 0 ℓ) (volume.prod volume) := by
      have hcB : ContinuousOn (fun z : Space m × ℝ => H z.swap) (C ×ˢ Icc 0 ℓ) :=
        hcontSwap.continuousOn
      have hiB := hcB.integrableOn_compact (μ := volume.prod volume) hcompactB
      exact hiB.mono_set (Set.prod_mono boxIoc_subset_boxIcc Ioc_subset_Icc_self)
    have htransform :
        (∫ x in B, fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          ∫ z in A, H z ∂(volume.prod volume) := by
      calc
        _ = ∫ z in e '' B, H z ∂volume := by
          simpa [H] using (heMP.setIntegral_image_emb e.measurableEmbedding
            (fun z => H z) B).symm
        _ = ∫ z in A, H z ∂(volume.prod volume) := by
          rw [heB, Measure.volume_eq_prod]
    have hline (y : Space m) :
        ∫ t in Ioc 0 ℓ, H (t, y) = 0 := by
      let x₀ : Space (m + 1) := e.symm (0, y)
      let q : ℝ → ℝ := fun t => g (Function.update x₀ i t)
      have hupdate (t : ℝ) : e.symm (t, y) = Function.update x₀ i t := by
        funext j
        rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, hji⟩
        · rw [hji]
          change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y i = Function.update x₀ i t i
          simp
        · rw [hji]
          change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y (i.succAbove k) =
            Function.update x₀ i t (i.succAbove k)
          simp [Fin.succAbove_ne]
          change y k = Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i 0 y (i.succAbove k)
          simp
      have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
        exact hg.comp (contDiff_update (k := (⊤ : ℕ∞)) x₀ i)
      have hqper : ∀ t, q (t + ℓ) = q t := by
        intro t
        dsimp [q]
        have h : Function.update x₀ i (t + ℓ) =
            Function.update (Function.update x₀ i t) i ((Function.update x₀ i t) i + ℓ) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [h]
        exact hper _
      have hderiv (t : ℝ) : deriv q t = H (t, y) := by
        have hcomp := fderiv_comp_deriv t (f := Function.update x₀ i) (l := g)
          (hg.differentiable (by norm_num)).differentiableAt
          (hasDerivAt_update x₀ i t).differentiableAt
        simpa [q, H, Function.comp_def, hupdate t, deriv_update,
          PParabolic.FunctionSpaces.Internal.basisVec] using hcomp
      calc
        _ = ∫ t in (0 : ℝ)..ℓ, deriv q t := by
          rw [← intervalIntegral.integral_of_le hℓ.le]
          apply intervalIntegral.integral_congr
          intro t ht
          rw [hderiv]
        _ = 0 := integral_periodic_deriv_zero q hq hqper
    calc
      (∫ x in B, fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          ∫ z in A, H z ∂(volume.prod volume) := htransform
      _ = ∫ z in B' ×ˢ Ioc 0 ℓ, H z.swap ∂(volume.prod volume) := by
        exact (setIntegral_prod_swap (Ioc 0 ℓ) B' H).symm
      _ = ∫ y in B', ∫ t in Ioc 0 ℓ, H (t, y) ∂volume ∂volume := by
        exact setIntegral_prod (fun z : Space m × ℝ => H z.swap) hintB
      _ = 0 := by
        calc
          _ = ∫ y in B', (0 : ℝ) ∂volume := by
            apply integral_congr_ae
            filter_upwards with y
            exact hline y
          _ = 0 := by simp


private theorem periodic_box_integration_by_parts {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f g : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin n)
    (hperF : ∀ x, f (Function.update x i (x i + ℓ)) = f x)
    (hperG : ∀ x, g (Function.update x i (x i + ℓ)) = g x) :
    ∫ x in boxIoc n ℓ, fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * g x =
      -∫ x in boxIoc n ℓ, f x * fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  have hDf : Continuous (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hf.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hDg : Continuous (fun x => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hg.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hboxCompact : IsCompact (boxIcc n ℓ) := by
    dsimp [boxIcc]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hleftInt : IntegrableOn
      (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * g x)
      (boxIoc n ℓ) volume := by
    have hc := (hDf.mul hg.continuous).continuousOn.integrableOn_compact
      (μ := volume) hboxCompact
    exact hc.mono_set boxIoc_subset_boxIcc
  have hrightInt : IntegrableOn
      (fun x => f x * fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (boxIoc n ℓ) volume := by
    have hc := (hf.continuous.mul hDg).continuousOn.integrableOn_compact
      (μ := volume) hboxCompact
    exact hc.mono_set boxIoc_subset_boxIcc
  let w : Space n → ℝ := fun x => f x * g x
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hf.mul hg
  have hperW : ∀ x, w (Function.update x i (x i + ℓ)) = w x := by
    intro x
    simp only [w, hperF, hperG]
  have hzero := integral_box_periodic_deriv_zero hℓ w hw i hperW
  have hderiv (x : Space n) :
      fderiv ℝ w x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * g x +
          f x * fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [fderiv_fun_mul
      ((hf.differentiable (by norm_num)).differentiableAt)
      ((hg.differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum :
      (∫ x in boxIoc n ℓ,
        fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * g x) +
      ∫ x in boxIoc n ℓ,
        f x * fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    calc
      _ = ∫ x in boxIoc n ℓ,
          fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * g x +
            f x * fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
              symm
              exact integral_add hleftInt hrightInt
      _ = ∫ x in boxIoc n ℓ, fderiv ℝ w x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hderiv]
      _ = 0 := hzero
  linarith

private theorem smooth_periodic_weak_gradient {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f : FlatTorus n ℓ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ quotient ℓ)) :
    IsPeriodicWeakGradient f (periodicGradient ℓ f) := by
  intro φ hφ i
  let c : Space n := fun _ => ℓ / 2
  let μ := torusVolume n ℓ
  let q : Space n → FlatTorus n ℓ := quotient ℓ
  let F : Space n → ℝ := f ∘ q
  let G : Space n → ℝ := φ ∘ q
  have hcell : cell ℓ c = boxIoc n ℓ := by
    ext x
    simp [cell, boxIoc, c, sub_self, add_halves]
  have hMP := measurePreserving_quotient_cell ℓ c
  have hfcont : Continuous f := continuous_of_continuous_quotient_lift hf.continuous
  have hφcont : Continuous φ := continuous_of_continuous_quotient_lift hφ.continuous
  have hgradFcont : Continuous (periodicGradient ℓ f) := continuous_periodicGradient hf
  have hgradGcont : Continuous (periodicGradient ℓ φ) := continuous_periodicGradient hφ
  have heval : Continuous (fun v : HilbertVec n => v i) := by fun_prop
  have hleftcont : Continuous (fun z => f z * periodicGradient ℓ φ z i) := by
    exact hfcont.mul (heval.comp hgradGcont)
  have hrightcont : Continuous (fun z => periodicGradient ℓ f z i * φ z) := by
    exact (heval.comp hgradFcont).mul hφcont
  have hleftTrans :
      (∫ z, f z * periodicGradient ℓ φ z i ∂μ) =
        ∫ x in cell ℓ c, f (q x) * periodicGradient ℓ φ (q x) i := by
    change (∫ z, f z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) = _
    rw [← hMP.map_eq]
    exact integral_map hMP.measurable.aemeasurable hleftcont.aestronglyMeasurable
  have hrightTrans :
      (∫ z, periodicGradient ℓ f z i * φ z ∂μ) =
        ∫ x in cell ℓ c, periodicGradient ℓ f (q x) i * φ (q x) := by
    change (∫ z, periodicGradient ℓ f z i * φ z ∂torusVolume n ℓ) = _
    rw [← hMP.map_eq]
    exact integral_map hMP.measurable.aemeasurable hrightcont.aestronglyMeasurable
  have hperF : ∀ x, F (Function.update x i (x i + ℓ)) = F x := by
    intro x
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j
      simp [q, quotient]
    · simp [q, quotient, Function.update_of_ne, hj]
  have hperG : ∀ x, G (Function.update x i (x i + ℓ)) = G x := by
    intro x
    apply congrArg φ
    funext j
    by_cases hj : j = i
    · subst j
      simp [q, quotient]
    · simp [q, quotient, Function.update_of_ne, hj]
  have hbox := periodic_box_integration_by_parts (ℓ := ℓ) Fact.out G F hφ hf i hperG hperF
  have hgradGcoord (x : Space n) :
      periodicGradient ℓ φ (q x) i =
        fderiv ℝ G x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have h := periodicGradient_pullback (u := φ) hφ x
    have hi := congrArg (fun v : HilbertVec n => v i) h
    simpa [G, q, HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec] using hi
  have hgradFcoord (x : Space n) :
      periodicGradient ℓ f (q x) i =
        fderiv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have h := periodicGradient_pullback (u := f) hf x
    have hi := congrArg (fun v : HilbertVec n => v i) h
    simpa [F, q, HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec] using hi
  rw [hcell] at hleftTrans hrightTrans
  calc
    (∫ z, f z * periodicGradient ℓ φ z i ∂μ) =
        ∫ x in boxIoc n ℓ, f (q x) * periodicGradient ℓ φ (q x) i := hleftTrans
    _ = ∫ x in boxIoc n ℓ,
        fderiv ℝ G x (PParabolic.FunctionSpaces.Internal.basisVec i) * F x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hgradGcoord]
      simp only [F]
      exact mul_comm _ _
    _ = -∫ x in boxIoc n ℓ,
        G x * fderiv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i) := hbox
    _ = -(∫ z, periodicGradient ℓ f z i * φ z ∂μ) := by
      rw [hrightTrans]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [hgradFcoord]
      simp only [G]
      exact mul_comm _ _

private theorem memLp_continuous_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    (f : FlatTorus n ℓ → E) (hf : Continuous f) :
    MemLp f q (torusVolume n ℓ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards with z
  exact hC (f z) ⟨z, Set.mem_univ _, rfl⟩

theorem exists_smooth_graph {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    {f : FlatTorus n ℓ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ quotient ℓ)) :
    ∃ u : Graph n ℓ p, (value u : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] f ∧
      (gradient u : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ] periodicGradient ℓ f ∧
      (value2 u : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] f := by
  let hfcont : Continuous f := continuous_of_continuous_quotient_lift hf.continuous
  let hgradcont : Continuous (periodicGradient ℓ f) := continuous_periodicGradient hf
  have hLp : MemLp f p.q (torusVolume n ℓ) := memLp_continuous_torus f hfcont
  have hgradLp : MemLp (periodicGradient ℓ f) p.q (torusVolume n ℓ) :=
    memLp_continuous_torus (periodicGradient ℓ f) hgradcont
  have hL2 : MemLp f 2 (torusVolume n ℓ) := memLp_continuous_torus f hfcont
  let w : GraphProduct n ℓ p := WithLp.toLp 1
    ((hLp.toLp f : ValueLp n ℓ p),
      WithLp.toLp 1 ((hgradLp.toLp (periodicGradient ℓ f) : GradientLp n ℓ p),
        (hL2.toLp f : ValueL2 n ℓ)))
  have hw : GraphConditions w := by
    constructor
    · filter_upwards [hLp.coeFn_toLp, hL2.coeFn_toLp] with z hz₁ hz₂
      exact hz₁.trans hz₂.symm
    · intro φ hφ i
      have hweak := smooth_periodic_weak_gradient hf φ hφ i
      calc
        (∫ z, w.fst z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) =
            ∫ z, f z * periodicGradient ℓ φ z i ∂torusVolume n ℓ := by
              apply integral_congr_ae
              filter_upwards [hLp.coeFn_toLp] with z hz
              have hval : (WithLp.fst w) z = f z := by
                change (hLp.toLp f) z = f z
                exact hz
              rw [hval]
        _ = -(∫ z, periodicGradient ℓ f z i * φ z ∂torusVolume n ℓ) := hweak
        _ = -(∫ z, w.snd.fst z i * φ z ∂torusVolume n ℓ) := by
              congr 1
              apply integral_congr_ae
              filter_upwards [hgradLp.coeFn_toLp] with z hz
              have hgrad : (WithLp.snd w).fst z = periodicGradient ℓ f z := by
                change (hgradLp.toLp (periodicGradient ℓ f)) z = periodicGradient ℓ f z
                exact hz
              rw [hgrad]
  let u : Graph n ℓ p := ⟨w, hw⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · exact hLp.coeFn_toLp
  · exact hgradLp.coeFn_toLp
  · exact hL2.coeFn_toLp

end PParabolic.FunctionSpaces.Internal.Periodic
