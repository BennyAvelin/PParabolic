/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.Comparison.DifferenceEnergy.ScalarTensorDensity
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval

import PParabolic.FunctionSpaces.Sobolev.LpCoordinates

/-! Density of smooth space-time Dirichlet profiles and their normalized unit balls. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Finite sums of smooth
time-space tensors built from supported-smooth spatial Dirichlet elements are
dense in the fixed Bochner carrier on every finite interval. -/
theorem dense_smooth_tensor_sums (b T : ℝ) (hbt : b < T) :
    Dense (AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T
        {v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
          ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
            (hc : HasCompactSupport ψ),
            ∃ hs : tsupport ψ ⊆ D,
              v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hc hs}) :
      Set (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let A : Set E := {v | ∃ (ψ : PParabolic.Space n → ℝ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ),
      ∃ hs : tsupport ψ ⊆ D,
        v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hc hs}
  let C : Set E := Set.univ
  let G := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let : IsSeparable (PParabolic.FunctionSpaces.spatialMeasure D) := inferInstance
  let : SecondCountableTopology (PParabolic.FunctionSpaces.GradientLp p D) := inferInstance
  let : SecondCountableTopology E := G.isometry.isEmbedding.secondCountableTopology
  have hC0 : (0 : E) ∈ C := Set.mem_univ _
  have hCA : C ⊆ closure A := by
    intro v hv
    exact PParabolic.FunctionSpaces.DirichletSpace.dense_supportedSmooth v
  intro U
  have hU : (Lp.memLp U).toLp (fun t => U t) ∈
      closure (AddSubmonoid.closure
        (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) :
        Set (Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :=
    PParabolic.Comparison.Internal.cone_profile_mem_smooth_tensor_sum_closure
      p b T hbt A C hC0 hCA (fun t => U t) (Lp.memLp U)
      (Eventually.of_forall fun _ => Set.mem_univ _)
  simpa only [Lp.toLp_coeFn] using hU

/-- Classes represented by one
jointly smooth, compactly supported space-time test and its spatial slices. -/
@[irreducible] def smoothIntervalProfiles (b T : ℝ) :
    Set (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
  {U | ∃ (Φ : PParabolic.Space n × ℝ → ℝ)
      (_hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (_hcΦ : HasCompactSupport Φ)
      (_hsΦ : tsupport Φ ⊆ D ×ˢ Ioo b T)
      (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      U = hZ.toLp Z ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
          (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
          (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
          Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            (fun x => Φ (x, t.val)) hψ hcψ hsψ}

private theorem smoothScalarTensor_mem_jointProfileSet (b T : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ PParabolic.Comparison.Internal.smoothScalarTensorSet p b T
      {v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
        ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
          (hcψ : HasCompactSupport ψ),
          ∃ hsψ : tsupport ψ ⊆ D,
            v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ}) :
    U ∈ smoothIntervalProfiles (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b T := by
  rcases hU with ⟨v, hv, θ, hθ, hcθ, hsθ, hθ₀, rfl⟩
  rcases hv with ⟨ψ, hψ, hcψ, hsψ, rfl⟩
  let Φ : PParabolic.Space n × ℝ → ℝ := fun y => θ y.2 * ψ y.1
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => θ t.val •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
  let v₀ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
  let a : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t => θ t.val
  let ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      ((hθ.continuous.memLp_of_hasCompactSupport hcθ).restrict (Ioo b T))
  have hv : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => v₀)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_const v₀
  let hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => a t • v₀) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    exact hv.smul ha
  have htime : PParabolic.Comparison.Internal.smoothTimeClass p b T θ hθ hcθ =
      ha.toLp a := by
    rfl
  unfold smoothIntervalProfiles
  change ∃ (Φ' : PParabolic.Space n × ℝ → ℝ)
      (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ') (hcΦ : HasCompactSupport Φ')
      (hsΦ : tsupport Φ' ⊆ D ×ˢ Ioo b T)
      (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      PParabolic.Comparison.Internal.scalarTimeTensor p b T v₀
        (PParabolic.Comparison.Internal.smoothTimeClass p b T θ hθ hcθ) = hZ.toLp Z ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ' (x, t.val)))
          (hcψ : HasCompactSupport (fun x => Φ' (x, t.val)))
          (hsψ : tsupport (fun x => Φ' (x, t.val)) ⊆ D),
          Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            (fun x => Φ' (x, t.val)) hψ hcψ hsψ
  refine ⟨Φ, ?_, ?_, ?_, Z, hZ, ?_, ?_⟩
  · exact (hθ.comp contDiff_snd).mul (hψ.comp contDiff_fst)
  · have hs : Function.support Φ ⊆ tsupport ψ ×ˢ tsupport θ := by
      intro y hy
      exact ⟨subset_tsupport ψ (Function.mem_support.mpr
          (right_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy)))),
        subset_tsupport θ (Function.mem_support.mpr
          (left_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy))))⟩
    have hts := closure_minimal hs (isClosed_closure.prod isClosed_closure)
    exact (hcψ.prod hcθ).of_isClosed_subset isClosed_closure hts
  · have hs : Function.support Φ ⊆ tsupport ψ ×ˢ tsupport θ := by
      intro y hy
      exact ⟨subset_tsupport ψ (Function.mem_support.mpr
          (right_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy)))),
        subset_tsupport θ (Function.mem_support.mpr
          (left_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy))))⟩
    have hts := closure_minimal hs (isClosed_closure.prod isClosed_closure)
    exact hts.trans (prod_mono hsψ hsθ)
  · apply Lp.ext
    rw [htime]
    have hrep := PParabolic.Comparison.Internal.scalarTimeTensor_coeFn p b T v₀ a ha
    have hZrep := hZ.coeFn_toLp
    filter_upwards [hrep, hZrep] with t hrep' hZrep'
    rw [hrep', hZrep']
  · intro t
    let hslice : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => θ t.val * ψ x) :=
      by simpa only [smul_eq_mul] using hψ.const_smul (θ t.val)
    let hcslice : HasCompactSupport (fun x : PParabolic.Space n => θ t.val * ψ x) :=
      hcψ.mono' (by
        intro x hx
        apply subset_tsupport ψ
        apply Function.mem_support.mpr
        exact right_ne_zero_of_mul (Function.mem_support.mp hx))
    have hsslice : tsupport (fun x : PParabolic.Space n => θ t.val * ψ x) ⊆ D :=
      (tsupport_mul_subset_right (f := fun _ : PParabolic.Space n => θ t.val)
        (g := ψ)).trans hsψ
    refine ⟨hslice, hcslice, hsslice, ?_⟩
    change θ t.val • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => θ t.val * ψ x) hslice hcslice hsslice
    exact (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (D := D) (hn := hn) (p := p)
      (ho := ho) (hb := hb) (θ t.val) ψ hψ hcψ hsψ).symm

private def jointProfileSubmonoid (b T : ℝ) :
    AddSubmonoid (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) where
  carrier := smoothIntervalProfiles (n := n) (hn := hn) (p := p) (D := D)
    (ho := ho) (hb := hb) b T
  zero_mem' := by
    change (0 : Lp _ _ _) ∈ smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T
    unfold smoothIntervalProfiles
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, (fun _ => 0), MemLp.zero,
      ?_, ?_⟩
    · simp
    · simp
    · intro t
      refine ⟨contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
      · simp
      · have hzero := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (D := D) (hn := hn) (p := p)
          (ho := ho) (hb := hb) (0 : ℝ) (fun _ : PParabolic.Space n => 0)
          contDiff_const HasCompactSupport.zero (by simp)
        simpa using hzero.symm
  add_mem' := by
    intro U V hU hV
    unfold smoothIntervalProfiles at hU hV
    rcases hU with ⟨Φ, hΦ, hcΦ, hsΦ, Z, hZ, hU, hsliceU⟩
    rcases hV with ⟨Ψ, hΨ, hcΨ, hsΨ, W, hW, hV, hsliceV⟩
    change U + V ∈ smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T
    unfold smoothIntervalProfiles
    refine ⟨Φ + Ψ, hΦ.add hΨ, hcΦ.add hcΨ,
      (tsupport_add Φ Ψ).trans (Set.union_subset hsΦ hsΨ), Z + W, hZ.add hW, ?_, ?_⟩
    · rw [hU, hV]
      apply Lp.ext
      filter_upwards [hZ.coeFn_toLp, hW.coeFn_toLp,
        (hZ.add hW).coeFn_toLp,
        Lp.coeFn_add (hZ.toLp Z) (hW.toLp W)] with t hZ' hW' hsum hadd
      calc
        ((hZ.toLp Z + hW.toLp W : Lp _ _ _) :
            PParabolic.FunctionSpaces.Evolution.Time b T →
              PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) t =
          (hZ.toLp Z : PParabolic.FunctionSpaces.Evolution.Time b T → _ ) t +
            (hW.toLp W : PParabolic.FunctionSpaces.Evolution.Time b T → _ ) t := hadd
        _ = Z t + W t := by rw [hZ', hW']
        _ = ((hZ.add hW).toLp (Z + W) :
            PParabolic.FunctionSpaces.Evolution.Time b T → _) t := hsum.symm
    · intro t
      obtain ⟨hφ, hcφ, hsφ, hvalφ⟩ := hsliceU t
      obtain ⟨hψ, hcψ, hsψ, hvalψ⟩ := hsliceV t
      refine ⟨hφ.add hψ, hcφ.add hcψ,
        (tsupport_add _ _).trans (Set.union_subset hsφ hsψ), ?_⟩
      change Z t + W t = _
      rw [hvalφ, hvalψ]
      exact (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_add _ _ hφ hψ hcφ hcψ hsφ hsψ).symm

private theorem smoothScalarTensor_mem_jointProfileSubmonoid (b T : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ PParabolic.Comparison.Internal.smoothScalarTensorSet p b T
      {v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
        ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
          (hcψ : HasCompactSupport ψ),
          ∃ hsψ : tsupport ψ ⊆ D,
            v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ}) :
    U ∈ jointProfileSubmonoid b T :=
  smoothScalarTensor_mem_jointProfileSet b T U hU

private theorem smoothScalarTensor_smul_mem_closure (b T c : ℝ)
    (A : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hA : ∀ v ∈ A, c • v ∈ A)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) :
    c • U ∈ AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) := by
  rcases hU with ⟨v, hv, θ, hθ, hcθ, hsθ, hθ₀, hEq⟩
  rw [hEq]
  have hsmul := (PParabolic.Comparison.Internal.scalarTimeTensor p b T).map_smul
    c v
  have hpoint := congrArg (fun f => f
    (PParabolic.Comparison.Internal.smoothTimeClass p b T θ hθ hcθ)) hsmul
  apply AddSubmonoid.subset_closure
  refine ⟨c • v, hA v hv, θ, hθ, hcθ, hsθ, hθ₀, ?_⟩
  exact hpoint.symm

private theorem supportedSmoothSet_smul (c : ℝ)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : v ∈ {w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
      ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hcψ : HasCompactSupport ψ), ∃ hsψ : tsupport ψ ⊆ D,
          w = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ}) :
    c • v ∈ {w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
      ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hcψ : HasCompactSupport ψ), ∃ hsψ : tsupport ψ ⊆ D,
          w = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ} := by
  rcases hv with ⟨ψ, hψ, hcψ, hsψ, rfl⟩
  let ψ' : PParabolic.Space n → ℝ := fun x => c * ψ x
  let hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := by
    simpa only [ψ', smul_eq_mul] using hψ.const_smul c
  let hcψ' : HasCompactSupport ψ' := hcψ.mono' (by
    intro x hx
    apply subset_tsupport ψ
    apply Function.mem_support.mpr
    exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa [ψ'] using hx)))
  have hsψ' : tsupport ψ' ⊆ D := by
    exact (tsupport_mul_subset_right (f := fun _ : PParabolic.Space n => c)
      (g := ψ)).trans hsψ
  refine ⟨ψ', hψ', hcψ', hsψ', ?_⟩
  exact (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (D := D) (hn := hn) (p := p)
    (ho := ho) (hb := hb) c ψ hψ hcψ hsψ).symm

private theorem smoothTensorClosure_smul (b T c : ℝ)
    (A : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hA : ∀ v ∈ A, c • v ∈ A)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A)) :
    c • U ∈ AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) := by
  induction hU using AddSubmonoid.closure_induction with
  | mem x hx =>
      exact smoothScalarTensor_smul_mem_closure b T c A hA x hx
  | zero => simp
  | add x y hx hy ihx ihy =>
      simpa [smul_add] using AddSubmonoid.add_mem
        (AddSubmonoid.closure
          (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A)) ihx ihy

private theorem dense_smul_unitBall_closure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X)
    (hS : Dense S) (hsmul : ∀ (c : ℝ) (x : X), x ∈ S → c • x ∈ S)
    (u : X) (hu : ‖u‖ ≤ 1) :
    u ∈ closure {x : X | x ∈ S ∧ ‖x‖ ≤ 1} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv, hdist⟩ :=
    (Metric.mem_closure_iff.mp (hS u)) (ε / 3) (by linarith)
  have hdist' : dist v u < ε / 3 := by simpa only [dist_comm] using hdist
  let a : ℝ := (max 1 ‖v‖)⁻¹
  let w : X := a • v
  have hmax : 0 < max 1 ‖v‖ := by positivity
  have ha0 : 0 ≤ a := inv_nonneg.mpr (le_of_lt hmax)
  have hnormw : ‖w‖ ≤ 1 := by
    have hquot : ‖v‖ / max 1 ‖v‖ ≤ 1 :=
      (div_le_one₀ hmax).2 (le_max_right 1 ‖v‖)
    change ‖a • v‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    simpa [a, div_eq_mul_inv, mul_comm] using hquot
  have hcorr : dist w v ≤ dist v u := by
    by_cases hvlarge : 1 ≤ ‖v‖
    · have hmax' : max 1 ‖v‖ = ‖v‖ := max_eq_right hvlarge
      have hvpos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hvlarge
      have ha : a = ‖v‖⁻¹ := by simp [a, hmax']
      have hinv : ‖v‖⁻¹ ≤ 1 := (inv_le_one₀ hvpos).2 hvlarge
      have hle : ‖v‖⁻¹ - 1 ≤ 0 := by
        linarith
      have hnorm : dist w v = ‖v‖ - 1 := by
        rw [dist_eq_norm, show w - v = (a - 1) • v by
          simp [w, sub_smul]]
        rw [norm_smul, Real.norm_eq_abs, ha, abs_of_nonpos hle]
        calc
          -(‖v‖⁻¹ - 1) * ‖v‖ = (1 - ‖v‖⁻¹) * ‖v‖ := by ring
          _ = ‖v‖ - 1 := by field_simp [ne_of_gt hvpos]
      have htri : ‖v‖ ≤ dist v u + ‖u‖ := by
        calc
          ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
          _ = dist v u + ‖u‖ := by rw [dist_eq_norm]
      rw [hnorm]
      nlinarith [hdist']
    · have hvsmall : ‖v‖ ≤ 1 := le_of_not_ge hvlarge
      have hmax' : max 1 ‖v‖ = 1 := max_eq_left hvsmall
      have ha : a = 1 := by simp [a, hmax']
      simp [w, ha]
  have htriangle : dist w u ≤ dist w v + dist v u := dist_triangle w v u
  have hsum : dist w v + dist v u ≤ dist v u + dist v u := by nlinarith [hcorr]
  have hfinal : dist w u ≤ dist v u + dist v u :=
    htriangle.trans hsum
  refine ⟨w, ⟨hsmul a v hv, hnormw⟩, ?_⟩
  have hfinal' : dist u w ≤ dist v u + dist v u := by simpa only [dist_comm] using hfinal
  nlinarith [hfinal', hdist']

private theorem eLpNorm_ray_eq_finite_interval {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [ENormedAddMonoid E]
    (q : ℝ≥0∞) (b T : ℝ) (f : ℝ → E) (hzero : ∀ x, T ≤ x → f x = 0) :
    eLpNorm (fun t : {t : ℝ // b < t} => f t.val) q
      (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) =
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hmapRay : Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ)
      (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) = volume.restrict (Ioi b) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  have hmapFin : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = volume.restrict (Ioo b T) :=
    map_comap_subtype_coe measurableSet_Ioo volume
  have hEq : eLpNorm f q (volume.restrict (Ioi b)) =
      eLpNorm f q (volume.restrict (Ioo b T)) := by
    have hzeroAE : f =ᵐ[volume.restrict (Ioi b)] (Ioo b T).indicator f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      by_cases hxT : x < T
      · simp [Set.mem_Ioo.mpr ⟨hx, hxT⟩]
      · have hxnot : x ∉ Ioo b T := not_and_of_not_right _ hxT
        rw [Set.indicator_of_notMem hxnot]
        exact hzero x (le_of_not_gt hxT)
    rw [eLpNorm_congr_ae hzeroAE, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo]
    have hMeasure : (volume.restrict (Ioi b)).restrict (Ioo b T) =
        volume.restrict (Ioo b T) := by
      calc
        (volume.restrict (Ioi b)).restrict (Ioo b T) =
            volume.restrict (Ioo b T ∩ Ioi b) := by
          rw [Measure.restrict_restrict measurableSet_Ioo]
        _ = volume.restrict (Ioo b T) := by
          rw [Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    rw [hMeasure]
  calc
    eLpNorm (fun t : {t : ℝ // b < t} => f t.val) q
        (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) =
      eLpNorm f q (volume.restrict (Ioi b)) := by
        calc
          _ = eLpNorm f q (Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ)
              (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ))) := by
                change eLpNorm (f ∘ Subtype.val) q
                  (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) = _
                exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).eLpNorm_map_measure
                  (g := f) (p := q)
                  (μ := volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) |>.symm
          _ = eLpNorm f q (volume.restrict (Ioi b)) := by rw [hmapRay]
    _ = eLpNorm f q (volume.restrict (Ioo b T)) := hEq
    _ = eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      calc
        _ = eLpNorm f q (Measure.map
            (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by rw [hmapFin]
        _ = _ := by
          change eLpNorm f q (Measure.map
              (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
              (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
            eLpNorm (f ∘ Subtype.val) q
              (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
          exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure
            (g := f) (p := q) (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

private theorem memLp_contDiff_compact_ray (b : ℝ) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    MemLp (fun t : {t : ℝ // b < t} => θ t.val) p.q
      (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) := by
  let ν : Measure {t : ℝ // b < t} := volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)
  have hmap : Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ) ν = volume.restrict (Ioi b) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  have hglobal : MemLp θ p.q volume := hθ.continuous.memLp_of_hasCompactSupport hcθ
  have hrestrict : MemLp θ p.q (Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ) ν) := by
    rw [hmap]
    exact hglobal.restrict (Ioi b)
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff.mp hrestrict

private theorem exists_nonneg_smooth_ray (b : ℝ)
    (f : {t : ℝ // b < t} → ℝ)
    (hf : MemLp f p.q (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)))
    (hf0 : ∀ᵐ t ∂(volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)), 0 ≤ f t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioi b ∧ (∀ t, 0 ≤ θ t) ∧
      eLpNorm (fun t : {t : ℝ // b < t} => θ t.val - f t) p.q
        (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)) < ENNReal.ofReal ε := by
  classical
  let ν : Measure {t : ℝ // b < t} := volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)
  have hmap : Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ) ν = volume.restrict (Ioi b) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  let F : ℝ → ℝ := Function.extend (Subtype.val : {t : ℝ // b < t} → ℝ) f 0
  have hFval (t : {t : ℝ // b < t}) : F t.val = f t :=
    Subtype.coe_injective.extend_apply f 0 t
  have hF : MemLp F p.q (volume.restrict (Ioi b)) := by
    have hFcomp : MemLp (F ∘ Subtype.val) p.q ν := by
      convert hf using 1
      exact funext hFval
    have hFmap :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff.mpr hFcomp
    exact hmap ▸ hFmap
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨g, hgc, hgcd, hgerr⟩ := hF.exist_eLpNorm_sub_le
    p.q_lt_top.ne Fact.out hquarter
  obtain ⟨M, hM⟩ := hgc.isCompact.bddAbove
  let T : ℝ := max (b + 1) (M + 1)
  have hbT : b < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgsupp : tsupport g ⊆ Iio T := by
    intro x hx
    change x < T
    dsimp [T]
    exact lt_of_le_of_lt (hM hx) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hgzero (x : ℝ) (hx : T ≤ x) : g x = 0 := by
    by_contra hxg
    have hx' : x ∈ Function.support g := Function.mem_support.mpr hxg
    exact (not_le_of_gt (hgsupp (subset_tsupport g hx'))) hx
  let φ : ℝ → ℝ := fun x => max (g x) 0
  let νT := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hgFin : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val)
      p.q νT :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      ((hgcd.continuous.memLp_of_hasCompactSupport hgc).restrict (Ioo b T))
  have hφFin : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val)
      p.q νT := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
      sub_zero, neg_zero, max_self, φ] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart hgFin 0
  obtain ⟨a, ha, hlim⟩ := PParabolic.Comparison.Internal.exists_nonneg_scalar_smooth_sequence
    p b T hbT (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val) hφFin
    (Eventually.of_forall fun _ => le_max_right _ _)
  have hsmall : ∀ᶠ k : ℕ in atTop,
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => a k t.val - φ t.val)
        p.q νT < ENNReal.ofReal (ε / 4) := by
    exact hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hquarter))
  obtain ⟨k, hk⟩ := Filter.Eventually.exists hsmall
  let θ : ℝ → ℝ := a k
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := (ha k).1
  have hcθ : HasCompactSupport θ := (ha k).2.1
  have hsθ : tsupport θ ⊆ Ioo b T := (ha k).2.2.1
  have hθ0 : ∀ t, 0 ≤ θ t := (ha k).2.2.2
  have hθRay : MemLp (fun t : {t : ℝ // b < t} => θ t.val) p.q ν :=
    memLp_contDiff_compact_ray b θ hθ hcθ
  have hφRay : MemLp (fun t : {t : ℝ // b < t} => φ t.val) p.q ν := by
    simpa only [φ, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
      sub_zero, neg_zero, max_self] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart
        (memLp_contDiff_compact_ray b g hgcd hgc) 0
  have hθerr : eLpNorm (fun t : {t : ℝ // b < t} => θ t.val - φ t.val) p.q ν <
      ENNReal.ofReal (ε / 4) := by
    have hzero : ∀ x, T ≤ x → θ x - φ x = 0 := by
      intro x hx
      have hθx : θ x = 0 := by
        by_contra hnz
        have hx' : x ∈ Function.support θ := Function.mem_support.mpr hnz
        exact (not_le_of_gt (hsθ (subset_tsupport θ hx')).2) hx
      simp [hθx, φ, hgzero x hx]
    rw [eLpNorm_ray_eq_finite_interval p.q b T (fun x => θ x - φ x) hzero]
    exact hk
  have hgnorm : eLpNorm (fun t : {t : ℝ // b < t} => g t.val - f t) p.q ν =
      eLpNorm (F - g) p.q (volume.restrict (Ioi b)) := by
    have hmapErr : eLpNorm (F - g) p.q (volume.restrict (Ioi b)) =
        eLpNorm (fun t : {t : ℝ // b < t} => F t.val - g t.val) p.q ν := by
      calc
        _ = eLpNorm (F - g) p.q (Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ) ν) := by
          rw [hmap]
        _ = _ := by
          change eLpNorm (F - g) p.q (Measure.map (Subtype.val : {t : ℝ // b < t} → ℝ) ν) =
            eLpNorm ((F - g) ∘ Subtype.val) p.q ν
          exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).eLpNorm_map_measure
            (g := F - g) (p := p.q) (μ := ν)
    calc
      _ = eLpNorm (fun t : {t : ℝ // b < t} => g t.val - F t.val) p.q ν := by
        apply eLpNorm_congr_ae
        filter_upwards [Eventually.of_forall hFval] with t ht
        rw [ht]
      _ = eLpNorm (fun t : {t : ℝ // b < t} => F t.val - g t.val) p.q ν :=
        eLpNorm_sub_comm _ _ _ _
      _ = eLpNorm (F - g) p.q (volume.restrict (Ioi b)) := hmapErr.symm
  have hposErr : eLpNorm (fun t : {t : ℝ // b < t} => φ t.val - f t) p.q ν ≤
      eLpNorm (fun t : {t : ℝ // b < t} => g t.val - f t) p.q ν := by
    apply eLpNorm_mono_ae
    filter_upwards [hf0] with t hft
    have he := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_sub_le
      0 (g t.val) (f t)
    simpa only [Real.norm_eq_abs,
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
      sub_zero, neg_zero, max_self, max_eq_left hft, Pi.sub_apply, φ] using he
  have hposBound : eLpNorm (fun t : {t : ℝ // b < t} => φ t.val - f t) p.q ν ≤
      ENNReal.ofReal (ε / 4) := hposErr.trans (by rw [hgnorm]; exact hgerr)
  have htriangle : eLpNorm (fun t : {t : ℝ // b < t} => θ t.val - f t) p.q ν ≤
      eLpNorm (fun t : {t : ℝ // b < t} => θ t.val - φ t.val) p.q ν +
        eLpNorm (fun t : {t : ℝ // b < t} => φ t.val - f t) p.q ν := by
    have heq : (fun t : {t : ℝ // b < t} => θ t.val - f t) =
        (fun t => θ t.val - φ t.val) + (fun t => φ t.val - f t) := by
      funext t
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact eLpNorm_add_le (hθRay.1.sub hφRay.1) (hφRay.1.sub hf.1) Fact.out
  refine ⟨θ, hθ, hcθ, hsθ.trans Ioo_subset_Ioi_self, hθ0, ?_⟩
  have hsum : eLpNorm (fun t : {t : ℝ // b < t} => θ t.val - φ t.val) p.q ν +
      eLpNorm (fun t : {t : ℝ // b < t} => φ t.val - f t) p.q ν ≤
        ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
    add_le_add hθerr.le hposBound
  have hquarterAdd : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) =
      ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ ≤ eLpNorm (fun t : {t : ℝ // b < t} => θ t.val - φ t.val) p.q ν +
        eLpNorm (fun t : {t : ℝ // b < t} => φ t.val - f t) p.q ν := htriangle
    _ ≤ ENNReal.ofReal (ε / 2) := hsum.trans_eq hquarterAdd
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

private theorem exists_nonneg_smooth_sequence_ray (b : ℝ)
    (f : {t : ℝ // b < t} → ℝ)
    (hf : MemLp f p.q (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)))
    (hf0 : ∀ᵐ t ∂(volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ)), 0 ≤ f t) :
    ∃ a : ℕ → ℝ → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ Ioi b ∧ ∀ t, 0 ≤ a k t) ∧
      Tendsto (fun k => eLpNorm
        (fun t : {t : ℝ // b < t} => a k t.val - f t) p.q
        (volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ))) atTop (𝓝 0) := by
  have hδ : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.tendsto 0 |>.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hε (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  choose a had hc hs hnonneg herr using fun k : ℕ =>
    exists_nonneg_smooth_ray b f hf hf0 (1 / ((k : ℝ) + 1)) (hε k)
  refine ⟨a, fun k => ⟨had k, hc k, hs k, hnonneg k⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun _ => zero_le) (fun k => (herr k).le)

private abbrev rayScalarLp (b : ℝ) := Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)

private abbrev rayBochnerLp (b : ℝ) :=
  Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)

private def scalarTimeTensorRay (b : ℝ) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) :=
  (ContinuousLinearMap.lsmul ℝ ℝ
    (E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).flip.compLpL₂ p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)

private theorem scalarTimeTensorRay_coeFn (b : ℝ)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (a : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) :
    scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b v (ha.toLp a) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b] fun t => a t • v := by
  let B : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      ℝ →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have he := (B v).coeFn_compLp (ha.toLp a)
  filter_upwards [he, ha.coeFn_toLp] with t ht hat
  change (B v).compLp (ha.toLp a) t = a t • v
  rw [ht, hat]
  rfl

private theorem smooth_ray_sequence_memLp (b : ℝ)
    (θ : ℕ → ℝ → ℝ) (hθ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k))
    (hcθ : ∀ k, HasCompactSupport (θ k)) (k : ℕ) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.RayTime b => θ k t.val) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) :=
  memLp_contDiff_compact_ray (p := p) b (θ k) (hθ k) (hcθ k)

private theorem memLp_tendsto_toLp {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (f : α → X) (hf : MemLp f p.q μ)
    (g : ℕ → α → X) (hg : ∀ k, MemLp (g k) p.q μ)
    (hlim : Tendsto (fun k : ℕ => eLpNorm (g k - f) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (hg k).toLp (g k) : ℕ → Lp X p.q μ)
      atTop (𝓝 (hf.toLp f)) := by
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg f hf).mpr hlim

@[irreducible] private def smoothScalarTensorSetRay (b : ℝ)
    (A : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) :
    Set (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) :=
  {U | ∃ v ∈ A, ∃ (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
      (hcθ : HasCompactSupport θ) (_hsθ : tsupport θ ⊆ Ioi b)
      (_hθ0 : ∀ t, 0 ≤ θ t),
      U = scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
        (ho := ho) (hb := hb) b v
        ((memLp_contDiff_compact_ray b θ hθ hcθ).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.RayTime b => θ t.val))}

private abbrev supportedSmoothSpatialSet :
    Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  {v | ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ), ∃ hsψ : tsupport ψ ⊆ D,
        v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ}

@[irreducible] private def raySmoothTensorSumSet (b : ℝ) :
    Set (rayBochnerLp (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b) :=
  {U | U ∈ AddSubmonoid.closure (smoothScalarTensorSetRay b
    supportedSmoothSpatialSet)}

/-- Actual joint smooth tests
on the continuation time-space cylinder. -/
@[irreducible] def smoothRayProfiles (b : ℝ) :
    Set (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) :=
  {U | ∃ (Φ : PParabolic.Space n × ℝ → ℝ)
      (_hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (_hcΦ : HasCompactSupport Φ)
      (_hsΦ : tsupport Φ ⊆ D ×ˢ Ioi b)
      (Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)),
      U = hZ.toLp Z ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.RayTime b,
        ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
          (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
          (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
          Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            (fun x => Φ (x, t.val)) hψ hcψ hsψ}

private theorem smoothScalarTensorRay_mem_jointProfile (b : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))
    (hU : U ∈ smoothScalarTensorSetRay b supportedSmoothSpatialSet) :
    U ∈ smoothRayProfiles b := by
  unfold smoothScalarTensorSetRay at hU
  rcases hU with ⟨v, hv, θ, hθ, hcθ, hsθ, hθ₀, rfl⟩
  rcases hv with ⟨ψ, hψ, hcψ, hsψ, rfl⟩
  let Φ : PParabolic.Space n × ℝ → ℝ := fun y => θ y.2 * ψ y.1
  let Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => θ t.val •
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
  let v₀ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
  let a : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ := fun t => θ t.val
  let ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) :=
    memLp_contDiff_compact_ray b θ hθ hcθ
  let hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) := by
    have hLp : MemLp
        (scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
          (ho := ho) (hb := hb) b v₀ (ha.toLp a)) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) :=
      Lp.memLp _
    have hrep := scalarTimeTensorRay_coeFn (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b v₀ a ha
    have hZrep : Z =ᵐ[PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b] fun t => a t • v₀ := by
      filter_upwards with t
      rfl
    exact (memLp_congr_ae (hrep.trans hZrep.symm)).1 hLp
  unfold smoothRayProfiles
  refine ⟨Φ, ?_, ?_, ?_, Z, hZ, ?_, ?_⟩
  · exact (hθ.comp contDiff_snd).mul (hψ.comp contDiff_fst)
  · have hs : Function.support Φ ⊆ tsupport ψ ×ˢ tsupport θ := by
      intro y hy
      exact ⟨subset_tsupport ψ (Function.mem_support.mpr
          (right_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy)))),
        subset_tsupport θ (Function.mem_support.mpr
          (left_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy))))⟩
    have hts := closure_minimal hs (isClosed_closure.prod isClosed_closure)
    exact (hcψ.prod hcθ).of_isClosed_subset isClosed_closure hts
  · have hs : Function.support Φ ⊆ tsupport ψ ×ˢ tsupport θ := by
      intro y hy
      exact ⟨subset_tsupport ψ (Function.mem_support.mpr
          (right_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy)))),
        subset_tsupport θ (Function.mem_support.mpr
          (left_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ] using hy))))⟩
    have hts := closure_minimal hs (isClosed_closure.prod isClosed_closure)
    exact hts.trans (prod_mono hsψ hsθ)
  · apply Lp.ext
    have hrep := scalarTimeTensorRay_coeFn (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b v₀ a ha
    have hZrep := hZ.coeFn_toLp
    filter_upwards [hrep, hZrep] with t hrep' hZrep'
    rw [hrep', hZrep']
  · intro t
    let hslice : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : PParabolic.Space n => θ t.val * ψ x) :=
      by simpa only [smul_eq_mul] using hψ.const_smul (θ t.val)
    let hcslice : HasCompactSupport
        (fun x : PParabolic.Space n => θ t.val * ψ x) :=
      hcψ.mono' (by
        intro x hx
        apply subset_tsupport ψ
        apply Function.mem_support.mpr
        exact right_ne_zero_of_mul (Function.mem_support.mp hx))
    have hsslice : tsupport (fun x : PParabolic.Space n => θ t.val * ψ x) ⊆ D :=
      (tsupport_mul_subset_right (f := fun _ : PParabolic.Space n => θ t.val)
        (g := ψ)).trans hsψ
    refine ⟨hslice, hcslice, hsslice, ?_⟩
    change θ t.val • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => θ t.val * ψ x) hslice hcslice hsslice
    exact (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (D := D) (hn := hn) (p := p)
      (ho := ho) (hb := hb) (θ t.val) ψ hψ hcψ hsψ).symm

private def jointProfileContinuationSubmonoid (b : ℝ) :
    AddSubmonoid (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) where
  carrier := smoothRayProfiles b
  zero_mem' := by
    change (0 : Lp _ _ _) ∈ smoothRayProfiles b
    unfold smoothRayProfiles
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, (fun _ => 0), MemLp.zero,
      ?_, ?_⟩
    · simp
    · symm
      exact MemLp.toLp_zero MemLp.zero
    · intro t
      refine ⟨contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
      · simp
      · have hzero := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (D := D) (hn := hn) (p := p)
          (ho := ho) (hb := hb) (0 : ℝ) (fun _ : PParabolic.Space n => 0)
          contDiff_const HasCompactSupport.zero (by simp)
        simpa using hzero.symm
  add_mem' := by
    intro U V hU hV
    unfold smoothRayProfiles at hU hV
    rcases hU with ⟨Φ, hΦ, hcΦ, hsΦ, Z, hZ, hU, hsliceU⟩
    rcases hV with ⟨Ψ, hΨ, hcΨ, hsΨ, W, hW, hV, hsliceV⟩
    change U + V ∈ smoothRayProfiles b
    unfold smoothRayProfiles
    refine ⟨Φ + Ψ, hΦ.add hΨ, hcΦ.add hcΨ,
      (tsupport_add Φ Ψ).trans (Set.union_subset hsΦ hsΨ), Z + W, hZ.add hW, ?_, ?_⟩
    · rw [hU, hV]
      apply Lp.ext
      filter_upwards [hZ.coeFn_toLp, hW.coeFn_toLp,
        (hZ.add hW).coeFn_toLp,
        Lp.coeFn_add (hZ.toLp Z) (hW.toLp W)] with t hZ' hW' hsum hadd
      calc
        ((hZ.toLp Z + hW.toLp W : Lp _ _ _) : PParabolic.FunctionSpaces.Evolution.RayTime b →
            PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) t =
          (hZ.toLp Z : PParabolic.FunctionSpaces.Evolution.RayTime b → _) t + (hW.toLp W : PParabolic.FunctionSpaces.Evolution.RayTime b → _) t := hadd
        _ = Z t + W t := by rw [hZ', hW']
        _ = ((hZ.add hW).toLp (Z + W) : PParabolic.FunctionSpaces.Evolution.RayTime b → _) t := hsum.symm
    · intro t
      obtain ⟨hφ, hcφ, hsφ, hvalφ⟩ := hsliceU t
      obtain ⟨hψ, hcψ, hsψ, hvalψ⟩ := hsliceV t
      refine ⟨hφ.add hψ, hcφ.add hcψ,
        (tsupport_add _ _).trans (Set.union_subset hsφ hsψ), ?_⟩
      change Z t + W t = _
      rw [hvalφ, hvalψ]
      exact (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_add _ _ hφ hψ hcφ hcψ hsφ hsψ).symm

private theorem smoothScalarTensorRay_mem_jointProfileSubmonoid (b : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))
    (hU : U ∈ smoothScalarTensorSetRay b supportedSmoothSpatialSet) :
    U ∈ jointProfileContinuationSubmonoid b :=
  smoothScalarTensorRay_mem_jointProfile b U hU

private theorem jointProfileContinuation_smul (b c : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))
    (hU : U ∈ smoothRayProfiles b) :
    c • U ∈ smoothRayProfiles b := by
  unfold smoothRayProfiles at hU ⊢
  rcases hU with ⟨Φ, hΦ, hcΦ, hsΦ, Z, hZ, hU, hslice⟩
  let Φ' : PParabolic.Space n × ℝ → ℝ := fun z => c * Φ z
  let Z' : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => c • Z t
  have hΦ' : ContDiff ℝ (⊤ : ℕ∞) Φ' := by
    simpa only [Φ', smul_eq_mul] using hΦ.const_smul c
  have hcΦ' : HasCompactSupport Φ' := hcΦ.mono' (by
    intro z hz
    apply subset_tsupport Φ
    apply Function.mem_support.mpr
    exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa [Φ'] using hz)))
  have hsΦ' : tsupport Φ' ⊆ D ×ˢ Ioi b := by
    exact (tsupport_mul_subset_right (f := fun _ : PParabolic.Space n × ℝ => c)
      (g := Φ)).trans hsΦ
  have hZ' : MemLp Z' p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) := hZ.const_smul c
  refine ⟨Φ', hΦ', hcΦ', hsΦ', Z', hZ', ?_, ?_⟩
  · rw [hU]
    exact (MemLp.toLp_const_smul c hZ).symm
  · intro t
    obtain ⟨hψ, hcψ, hsψ, hval⟩ := hslice t
    let hψ' : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => c * Φ (x, t.val)) := by
      simpa only [smul_eq_mul] using hψ.const_smul c
    let hcψ' : HasCompactSupport (fun x : PParabolic.Space n => c * Φ (x, t.val)) :=
      hcψ.mono' (by
        intro x hx
        apply subset_tsupport (fun x : PParabolic.Space n => Φ (x, t.val))
        apply Function.mem_support.mpr
        exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa using hx)))
    have hsψ' : tsupport (fun x : PParabolic.Space n => c * Φ (x, t.val)) ⊆ D :=
      (tsupport_mul_subset_right (f := fun _ : PParabolic.Space n => c)
        (g := fun x => Φ (x, t.val))).trans hsψ
    refine ⟨hψ', hcψ', hsψ', ?_⟩
    change c • Z t =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => c * Φ (x, t.val)) hψ' hcψ' hsψ'
    rw [hval]
    exact (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (D := D) (hn := hn) (p := p)
      (ho := ho) (hb := hb) c (fun x => Φ (x, t.val)) hψ hcψ hsψ).symm

private theorem simple_scalar_tensor_decomposition_ray (b : ℝ)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.RayTime b)
      (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hs : MemLp s p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) :
    ∃ a : s.range → PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ,
      ∃ ha : ∀ i, MemLp (a i) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b),
      (∀ i t, 0 ≤ a i t) ∧
      hs.toLp s = ∑ i : s.range,
        scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
          (ho := ho) (hb := hb) b i.val ((ha i).toLp (a i)) := by
  classical
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let a : s.range → PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ := fun i t =>
    if i.val = 0 then 0 else {t | s t = i.val}.indicator (fun _ => (1 : ℝ)) t
  have ha (i : s.range) : MemLp (a i) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) := by
    by_cases hi : i.val = 0
    · simp [a, hi]
    · have hdom : MemLp (fun t => ‖i.val‖⁻¹ * ‖s t‖) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) :=
        hs.norm.const_mul ‖i.val‖⁻¹
      apply hdom.of_le ?_ ?_
      · have hm : Measurable (fun t : PParabolic.FunctionSpaces.Evolution.RayTime b =>
            {t | s t = i.val}.indicator (fun _ => (1 : ℝ)) t) :=
          measurable_const.indicator (s.measurableSet_fiber i.val)
        simpa [a, hi] using hm.aestronglyMeasurable
      · filter_upwards with t
        by_cases ht : s t = i.val
        · have hiNorm : ‖i.val‖ ≠ 0 := (norm_ne_zero_iff.mpr hi)
          have hbound : ‖a i t‖ ≤ ‖i.val‖⁻¹ * ‖s t‖ := le_of_eq (by
            calc
              ‖a i t‖ = 1 := by simp [a, hi, ht]
              _ = ‖i.val‖⁻¹ * ‖s t‖ := by rw [ht, inv_mul_cancel₀ hiNorm])
          change |a i t| ≤ |‖i.val‖⁻¹ * ‖s t‖|
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (i.val))),
            abs_of_nonneg (norm_nonneg (s t))]
          exact hbound
        · have hbound : ‖a i t‖ ≤ ‖i.val‖⁻¹ * ‖s t‖ := by
            calc
              ‖a i t‖ = 0 := by simp [a, hi, ht]
              _ ≤ ‖i.val‖⁻¹ * ‖s t‖ := by positivity
          change |a i t| ≤ |‖i.val‖⁻¹ * ‖s t‖|
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (i.val))),
            abs_of_nonneg (norm_nonneg (s t))]
          exact hbound
  refine ⟨a, ha, ?_, ?_⟩
  · intro i t
    by_cases hi : i.val = 0
    · simp [a, hi]
    · dsimp [a]
      rw [if_neg hi]
      exact indicator_nonneg (fun _ _ => by norm_num) t
  · have hpoint (t : PParabolic.FunctionSpaces.Evolution.RayTime b) :
        (∑ i : s.range, a i t • i.val) = s t := by
      let j : s.range := ⟨s t, s.mem_range_self t⟩
      have hj : s t = j.val := rfl
      rw [Finset.sum_eq_single j]
      · by_cases hz : j.val = 0
        · change (if j.val = 0 then 0 else
            {r | s r = j.val}.indicator (fun _ => (1 : ℝ)) t) • j.val = s t
          rw [if_pos hz, zero_smul]
          exact (hj.trans hz).symm
        · have hmem : t ∈ {r | s r = j.val} := by simpa using hj
          change (if j.val = 0 then 0 else
            {r | s r = j.val}.indicator (fun _ => (1 : ℝ)) t) • j.val = s t
          rw [if_neg hz, Set.indicator_of_mem hmem, one_smul]
      · intro i _ hij
        by_cases hi : i.val = 0
        · simp [a, hi]
        · have hne : s t ≠ i.val := by
            intro he
            exact hij (Subtype.ext (he.symm))
          have hnot : t ∉ {r | s r = i.val} := by simpa using hne
          simp [a, hi, hnot]
      · intro h
        exact False.elim (h (Finset.mem_univ j))
    apply Lp.ext
    have he : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b, ∀ i : s.range,
        scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
          (ho := ho) (hb := hb) b i.val ((ha i).toLp (a i)) t = a i t • i.val :=
      eventually_all.mpr (fun i => scalarTimeTensorRay_coeFn (n := n) (hn := hn)
        (p := p) (D := D) (ho := ho) (hb := hb) b i.val (a i) (ha i))
    filter_upwards [hs.coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : s.range =>
        scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
          (ho := ho) (hb := hb) b i.val ((ha i).toLp (a i))), he] with t ht hsum heq
    rw [ht, hsum]
    simp_rw [heq]
    exact (hpoint t).symm

private theorem ray_scalar_tensor_mem_smooth_closure (b : ℝ)
    (A : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hv : v ∈ closure A)
    (a : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))
    (ha0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b, 0 ≤ a t) :
    scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b v (ha.toLp a) ∈ closure (smoothScalarTensorSetRay b A) := by
  obtain ⟨θ, hspec, hlim⟩ := exists_nonneg_smooth_sequence_ray b a ha ha0
  let hθ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k) := fun k => (hspec k).1
  let hcθ : ∀ k, HasCompactSupport (θ k) := fun k => (hspec k).2.1
  let hsθ : ∀ k, tsupport (θ k) ⊆ Ioi b := fun k => (hspec k).2.2.1
  let hθ0 : ∀ k t, 0 ≤ θ k t := fun k => (hspec k).2.2.2
  let θLp : ℕ → rayScalarLp (p := p) b := fun k =>
    ((smooth_ray_sequence_memLp (p := p) b θ hθ hcθ k).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.RayTime b => θ k t.val) : rayScalarLp (p := p) b)
  have hθmem : ∀ k, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.RayTime b => θ k t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) := smooth_ray_sequence_memLp (p := p) b θ hθ hcθ
  have hθlim : Tendsto θLp atTop (𝓝 (ha.toLp a)) := by
    exact memLp_tendsto_toLp (p := p) (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) a ha
      (fun k t => θ k t.val) hθmem hlim
  -- Use the two factor limits separately, retaining their explicit filters.
  obtain ⟨vseq, hvseq, hvlim⟩ := mem_closure_iff_seq_limit.mp hv
  have hconv' := ((scalarTimeTensorRay (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b).continuous₂.tendsto (v, ha.toLp a)).comp
        (hvlim.prodMk_nhds hθlim)
  apply mem_closure_of_tendsto hconv'
  exact Eventually.of_forall fun k => by
    change scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b (vseq k) (θLp k) ∈ smoothScalarTensorSetRay b A
    unfold smoothScalarTensorSetRay
    refine ⟨vseq k, hvseq k, θ k, hθ k, hcθ k, hsθ k, hθ0 k, ?_⟩
    change scalarTimeTensorRay (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b (vseq k) (θLp k) = _
    congr 1

private theorem ray_simple_profile_mem_tensor_closure (b : ℝ)
    (A : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hA : ∀ v, v ∈ closure A)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.RayTime b)
      (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hs : MemLp s p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) :
    hs.toLp s ∈ closure (AddSubmonoid.closure (smoothScalarTensorSetRay b A) :
      Set (rayBochnerLp (p := p) b)) := by
  obtain ⟨a, ha, ha0, heq⟩ := simple_scalar_tensor_decomposition_ray b s hs
  let S : AddSubmonoid (rayBochnerLp (p := p) b) :=
    AddSubmonoid.closure (smoothScalarTensorSetRay b A)
  have hsimple : hs.toLp s ∈ S.topologicalClosure := by
    rw [heq]
    apply AddSubmonoid.sum_mem
    intro i hi
    have hscalar := ray_scalar_tensor_mem_smooth_closure (p := p) b A i.val
      (hA i.val) (a i) (ha i) (Eventually.of_forall (ha0 i))
    apply closure_mono (AddSubmonoid.subset_closure :
      smoothScalarTensorSetRay b A ⊆ (S : Set _)) hscalar
  exact hsimple

private theorem ray_smooth_tensor_sum_dense (b : ℝ) :
    Dense (raySmoothTensorSumSet (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b) := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let A : Set E := supportedSmoothSpatialSet
  let S : AddSubmonoid (rayBochnerLp (p := p) b) :=
    AddSubmonoid.closure (smoothScalarTensorSetRay b A)
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let : IsSeparable (PParabolic.FunctionSpaces.spatialMeasure D) := inferInstance
  let : SecondCountableTopology (PParabolic.FunctionSpaces.GradientLp p D) := inferInstance
  let G := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let : SecondCountableTopology E := G.isometry.isEmbedding.secondCountableTopology
  have hA : ∀ v, v ∈ closure A := by
    intro v
    exact PParabolic.FunctionSpaces.DirichletSpace.dense_supportedSmooth (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) v
  intro U
  let Z : PParabolic.FunctionSpaces.Evolution.RayTime b → E := fun t => U t
  have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) := Lp.memLp U
  have hrep : hZ.toLp Z = U := by
    apply Lp.ext
    exact hZ.coeFn_toLp
  rw [← hrep]
  obtain ⟨s, hs, hsC, hlim⟩ :=
    PParabolic.Comparison.Internal.exists_cone_simple_approximation
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) p Set.univ (Set.mem_univ (0 : E)) Z hZ
      (Eventually.of_forall fun _ => Set.mem_univ _)
  have hsimple (k : ℕ) : (hs k).toLp (s k) ∈ S.topologicalClosure :=
    ray_simple_profile_mem_tensor_closure (p := p) b A hA (s k) (hs k)
  have hLp : Tendsto (fun k : ℕ => ((hs k).toLp (s k) : rayBochnerLp (p := p) b))
      atTop (𝓝 (hZ.toLp Z)) :=
    memLp_tendsto_toLp (p := p) (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) Z hZ
      (fun k t => s k t) hs hlim
  have hSset : raySmoothTensorSumSet (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b = (S : Set _) := by
    ext V
    unfold raySmoothTensorSumSet
    change (V ∈ AddSubmonoid.closure (smoothScalarTensorSetRay b
      supportedSmoothSpatialSet)) ↔ V ∈ S
    rfl
  have hsimple' (k : ℕ) : (hs k).toLp (s k) ∈
      closure (raySmoothTensorSumSet (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b) := by
    rw [hSset]
    exact hsimple k
  exact isClosed_closure.mem_of_tendsto hLp (Eventually.of_forall hsimple')

/-- Actual joint smooth tests
are dense on finite cylinders in the fixed gradient-norm Bochner carrier. -/
theorem dense_smooth_interval_profiles (b T : ℝ) (hbt : b < T) :
    Dense (smoothIntervalProfiles (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b T) := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let A : Set E := {v | ∃ (ψ : PParabolic.Space n → ℝ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ),
      ∃ hsψ : tsupport ψ ⊆ D,
        v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ}
  let J := jointProfileSubmonoid (n := n) (hn := hn) (p := p) (D := D)
    (ho := ho) (hb := hb) b T
  have hgen : PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A ⊆ J := by
    intro U hU
    exact smoothScalarTensor_mem_jointProfileSubmonoid b T U hU
  have hcore : AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) ≤ J :=
    AddSubmonoid.closure_le.mpr hgen
  intro U
  apply closure_mono (show (AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A) : Set _) ⊆
        (smoothIntervalProfiles (n := n) (hn := hn) (p := p) (D := D)
          (ho := ho) (hb := hb) b T) from hcore)
  exact dense_smooth_tensor_sums (n := n) (hn := hn)
    (p := p) (D := D) (ho := ho) (hb := hb) b T hbt U

/-- The normalized unit ball
of actual joint smooth tests is dense on each finite cylinder. -/
theorem mem_closure_smooth_interval_profiles_unit_ball
    (b T : ℝ) (hbt : b < T)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hU : ‖U‖ ≤ 1) :
    U ∈ closure {V | V ∈ smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T ∧ ‖V‖ ≤ 1} := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let A : Set E := {v | ∃ (ψ : PParabolic.Space n → ℝ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ),
      ∃ hsψ : tsupport ψ ⊆ D,
        v = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ}
  let S : Set (Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A)
  have hA (c : ℝ) : ∀ v ∈ A, c • v ∈ A := by
    intro v hv
    simpa [A] using supportedSmoothSet_smul (D := D) (hn := hn)
      (p := p) (ho := ho) (hb := hb) c v hv
  have hSmul : ∀ (c : ℝ) (V : Lp E p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      V ∈ S → c • V ∈ S := by
    intro c V hV
    exact smoothTensorClosure_smul b T c A (hA c) V hV
  have hDense : Dense S :=
    dense_smooth_tensor_sums (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b T hbt
  have hball := dense_smul_unitBall_closure S hDense hSmul U hU
  let J := jointProfileSubmonoid (n := n) (hn := hn) (p := p)
    (D := D) (ho := ho) (hb := hb) b T
  have hgen : PParabolic.Comparison.Internal.smoothScalarTensorSet p b T A ⊆ J := by
    intro V hV
    exact smoothScalarTensor_mem_jointProfileSubmonoid b T V hV
  have hSsub : S ⊆ (J : Set _) := AddSubmonoid.closure_le.mpr hgen
  have hsubset : {V | V ∈ S ∧ ‖V‖ ≤ 1} ⊆
      {V | V ∈ smoothIntervalProfiles (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b T ∧ ‖V‖ ≤ 1} := by
    intro V hV
    exact ⟨hSsub hV.1, hV.2⟩
  exact closure_mono hsubset hball

private theorem joint_smooth_profile_density_continuation (b : ℝ) :
    Dense (smoothRayProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b) := by
  let J := jointProfileContinuationSubmonoid
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b
  have hgen : smoothScalarTensorSetRay (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b
      (supportedSmoothSpatialSet (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb)) ⊆ (J : Set _) := by
    intro U hU
    exact smoothScalarTensorRay_mem_jointProfileSubmonoid b U hU
  have hSsub : raySmoothTensorSumSet (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b ⊆ (J : Set _) := by
    intro U hU
    unfold raySmoothTensorSumSet at hU
    exact AddSubmonoid.closure_le.mpr hgen hU
  intro U
  apply closure_mono hSsub
  exact ray_smooth_tensor_sum_dense (n := n) (hn := hn) (p := p)
    (D := D) (ho := ho) (hb := hb) b U

private theorem joint_smooth_profile_unit_ball_density_continuation
    (b : ℝ)
    (U : rayBochnerLp (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) b) (hU : ‖U‖ ≤ 1) :
    U ∈ closure {V | V ∈ smoothRayProfiles
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b ∧
      ‖V‖ ≤ 1} := by
  let J := smoothRayProfiles
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b
  have hsmul : ∀ (c : ℝ) (V : rayBochnerLp (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b),
      V ∈ J → c • V ∈ J := by
    intro c V hV
    exact jointProfileContinuation_smul (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b c V hV
  exact dense_smul_unitBall_closure J
    (joint_smooth_profile_density_continuation (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b) hsmul U hU

/-- Actual joint smooth
profiles are dense in the exact Bochner Lp carrier, on finite cylinders and
the continuation ray, and their normalized unit balls are dense as well. -/
theorem dense_smooth_profiles_and_unit_balls :
    (∀ (b T : ℝ) (_hbt : b < T),
      Dense (smoothIntervalProfiles (n := n) (hn := hn) (p := p) (D := D)
        (ho := ho) (hb := hb) b T) ∧
      ∀ U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        ‖U‖ ≤ 1 →
          U ∈ closure {V | V ∈ smoothIntervalProfiles (n := n) (hn := hn)
            (p := p) (D := D) (ho := ho) (hb := hb) b T ∧ ‖V‖ ≤ 1}) ∧
    ∀ b : ℝ,
      Dense (smoothRayProfiles (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b) ∧
      ∀ U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b),
        ‖U‖ ≤ 1 →
          U ∈ closure {V | V ∈ smoothRayProfiles
            (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b ∧
            ‖V‖ ≤ 1} := by
  constructor
  · intro b T _hbt
    exact ⟨dense_smooth_interval_profiles
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b T _hbt,
      fun U hU => mem_closure_smooth_interval_profiles_unit_ball
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T _hbt U hU⟩
  · intro b
    exact ⟨joint_smooth_profile_density_continuation (n := n) (hn := hn)
        (p := p) (D := D) (ho := ho) (hb := hb) b,
      fun U hU => joint_smooth_profile_unit_ball_density_continuation
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b U hU⟩


end PParabolic.FunctionSpaces.Internal.Evolution
end
