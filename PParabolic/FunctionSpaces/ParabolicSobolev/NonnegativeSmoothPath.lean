/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.NonnegativeSmoothApproximation
import PParabolic.FunctionSpaces.TimeDependent.AffineProfileC1Approximation
import PParabolic.FunctionSpaces.GelfandTriple.TimeSmoothingEstimates

/-! Nonnegative smooth path approximation in the gradient-norm Dirichlet space. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff Convolution Pointwise

noncomputable section

namespace PParabolic.FunctionSpaces.DirichletSpace

private def ramp {b T : ℝ} (_hbt : b < T) {m : ℕ}
    (i : Fin (m + 2)) (t : ℝ) : ℝ :=
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)
  min (max (t - (b + (i.val : ℝ) * h)) 0) h / h

private theorem ramp_mono_start {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i j : Fin (m + 2)) (hij : i.val ≤ j.val) (t : ℝ) :
    ramp hbt j t ≤ ramp hbt i t := by
  have hstep : 0 < PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (by omega)
  have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
  have hac : b + (i.val : ℝ) *
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) ≤
      b + (j.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) := by
    have hmul := mul_le_mul_of_nonneg_right hij' hstep.le
    linarith
  have hclip : min (max (t - (b + (j.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2))) 0)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) ≤
      min (max (t - (b + (i.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2))) 0)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) := by
    apply min_le_min_right
    apply max_le_max
    · exact sub_le_sub_left hac t
    · exact le_rfl
  exact div_le_div_of_nonneg_right hclip hstep.le

private def hat {b T : ℝ} (hbt : b < T) {m : ℕ}
    (i : Fin (m + 1)) (t : ℝ) : ℝ :=
  ramp hbt i.castSucc t -
    ramp hbt i.succ t

private theorem hat_nonneg {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) (t : ℝ) :
    0 ≤ hat hbt i t := by
  unfold hat
  apply sub_nonneg.mpr
  apply ramp_mono_start hbt
  simp

private theorem sum_hat_telescope {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Fin (m + 2) → ℝ) (q : Fin (m + 3) → E)
    (hq0 : q 0 = 0) (hqT : q (Fin.last (m + 2)) = 0) :
    (∑ i : Fin (m + 1), (r i.castSucc - r i.succ) • q i.succ.castSucc) =
      q 0 + ∑ i : Fin (m + 2), r i • (q i.succ - q i.castSucc) := by
  classical
  let A := ∑ i : Fin (m + 1), r i.castSucc • q i.succ.castSucc
  let B := ∑ i : Fin (m + 1), r i.succ • q i.succ.castSucc
  let C := ∑ i : Fin (m + 2), r i • q i.succ
  let D := ∑ i : Fin (m + 2), r i • q i.castSucc
  have hlast : r (Fin.last (m + 1)) • q (Fin.last (m + 2)) = 0 := by
    rw [hqT]
    simp
  have hfirst : r 0 • q 0 = 0 := by rw [hq0]; simp
  have hAC : A = C := by
    have h := Fin.sum_univ_castSucc (fun i : Fin (m + 2) => r i • q i.succ)
    change C = A + r (Fin.last (m + 1)) • q (Fin.last (m + 2)) at h
    simpa [hlast] using h.symm
  have hBD : B = D := by
    have h := Fin.sum_univ_succ (fun i : Fin (m + 2) => r i • q i.castSucc)
    change D = r 0 • q 0 + B at h
    simpa [hfirst] using h.symm
  calc
    (∑ i : Fin (m + 1), (r i.castSucc - r i.succ) • q i.succ.castSucc) = A - B := by
      simp only [sub_smul, Finset.sum_sub_distrib, A, B]
    _ = C - D := by rw [hAC, hBD]
    _ = q 0 + ∑ i : Fin (m + 2), r i • (q i.succ - q i.castSucc) := by
      simp only [C, D]
      rw [hq0, zero_add, ← Finset.sum_sub_distrib]
      simp only [smul_sub]

private theorem hat_interpolant_eq {b T : ℝ} (hbt : b < T)
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Fin (m + 3) → E)
    (hq0 : q 0 = 0) (hqT : q (Fin.last (m + 2)) = 0)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (∑ i : Fin (m + 1), hat hbt i t.val • q i.succ.castSucc) =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (by omega) q t := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.affineProfile
  calc
    (∑ i : Fin (m + 1), hat hbt i t.val • q i.succ.castSucc) =
        q 0 + ∑ i : Fin (m + 2),
          ramp hbt i t.val • (q i.succ - q i.castSucc) := by
            simpa only [hat] using
              sum_hat_telescope (fun i => ramp hbt i t.val)
                q hq0 hqT
    _ = q 0 + ∑ i : Fin (m + 2),
          PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp hbt (by omega) i t •
            (q i.succ - q i.castSucc) := by
          congr 1

private theorem hat_continuous {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) :
    Continuous (hat hbt i) := by
  unfold hat ramp
  fun_prop

private theorem ramp_zero {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 2)) {t : ℝ}
    (ht : t ≤ b + (i.val : ℝ) *
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) :
    ramp hbt i t = 0 := by
  unfold ramp
  have harg : t - (b + (i.val : ℝ) *
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) ≤ 0 :=
    sub_nonpos.mpr ht
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt
    (show 0 < m + 2 by omega)
  simp [max_eq_right harg, min_eq_left hh.le]

private theorem ramp_one {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 2)) {t : ℝ}
    (ht : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) ≤
      t - (b + (i.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2))) :
    ramp hbt i t = 1 := by
  unfold ramp
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt
    (show 0 < m + 2 by omega)
  have harg : 0 ≤ t - (b + (i.val : ℝ) *
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) :=
    le_trans hh.le ht
  simp [max_eq_left harg, min_eq_right ht, div_self hh.ne']

private theorem hat_zero_before {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) {t : ℝ} (ht : t ≤ b) :
    hat hbt i t = 0 := by
  have hstep : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (by omega)).le
  have hnode (j : Fin (m + 2)) :
      b ≤ b + (j.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) := by
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)
  have hz (j : Fin (m + 2)) :
      t - (b + (j.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) ≤ 0 := by
    linarith [ht, hnode j]
  rw [hat,
    ramp_zero hbt i.castSucc (by simpa using hz i.castSucc),
    ramp_zero hbt i.succ (by simpa using hz i.succ)]
  simp

private theorem hat_zero_after {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) {t : ℝ} (ht : T ≤ t) :
    hat hbt i t = 0 := by
  have hstepPos : 0 < PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (by omega)
  have hmul : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) *
      ((m + 2 : ℕ) : ℝ) = T - b :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count (by omega)
  have hright (j : Fin (m + 2)) :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) ≤
        t - (b + (j.val : ℝ) *
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2)) := by
    have hj : (j.val : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hstepLe := mul_le_mul_of_nonneg_right hj hstepPos.le
    have hnode : b + (j.val : ℝ) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) +
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) ≤ T := by
      calc
        _ = b + ((j.val : ℝ) + 1) *
              PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) := by ring
        _ ≤ b + ((m + 2 : ℕ) : ℝ) *
              PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) := by linarith
        _ = T := by rw [mul_comm, hmul]; ring
    linarith [ht, hnode]
  rw [hat,
    ramp_one hbt i.castSucc (by simpa using hright i.castSucc),
    ramp_one hbt i.succ (by simpa using hright i.succ)]
  simp

private theorem hat_support_subset {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) :
    Function.support (hat hbt i) ⊆ Icc b T := by
  intro t ht
  by_contra hout
  simp only [mem_Icc, not_and_or, not_le] at hout
  rcases hout with hleft | hright
  · have hzero := hat_zero_before hbt i hleft.le
    have hne : hat hbt i t ≠ 0 := Function.mem_support.mp ht
    rw [hzero] at hne
    exact hne rfl
  · have hzero := hat_zero_after hbt i hright.le
    have hne : hat hbt i t ≠ 0 := Function.mem_support.mp ht
    rw [hzero] at hne
    exact hne rfl

private theorem hat_tsupport_subset {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) :
    tsupport (hat hbt i) ⊆ Icc b T := by
  apply closure_minimal (hat_support_subset hbt i)
  exact isClosed_Icc

private theorem hat_hasCompactSupport {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) :
    HasCompactSupport (hat hbt i) := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (hat_support_subset hbt i)

private def smoothedHat {b T : ℝ} (hbt : b < T) {m : ℕ}
    (i : Fin (m + 1)) (ε : {r : ℝ // 0 < r}) : ℝ → ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
    (hat hbt i)

private theorem smoothedHat_contDiff {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) (ε : {r : ℝ // 0 < r}) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedHat hbt i ε) := by
  apply PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing
  exact (hat_continuous hbt i).locallyIntegrable

private theorem smoothedHat_hasCompactSupport {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) (ε : {r : ℝ // 0 < r}) :
    HasCompactSupport (smoothedHat hbt i ε) := by
  change HasCompactSupport
    (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hat hbt i)
  exact HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε)
    (hat_hasCompactSupport hbt i)

private theorem timeKernel_tsupport_subset {ε : {r : ℝ // 0 < r}} :
    tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) ⊆
      Icc (-ε.val) ε.val := by
  apply closure_minimal
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
    exact Ioo_subset_Icc_self
  · exact isClosed_Icc

private theorem smoothedHat_tsupport_subset {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) (ε : {r : ℝ // 0 < r}) (hε : ε.val ≤ 1) :
    tsupport (smoothedHat hbt i ε) ⊆
      Icc (b - 1) (T + 1) := by
  change tsupport
    (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hat hbt i) ⊆ _
  have hconv : tsupport
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hat hbt i) ⊆
      tsupport (hat hbt i) +
        tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := by
    apply closure_minimal
    · exact (support_convolution_subset_swap
        (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans
        (Set.add_subset_add (subset_tsupport (hat hbt i))
          (subset_tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε)))
    · exact (hat_hasCompactSupport hbt i).isCompact.add
        (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).isCompact |>.isClosed
  have hsum : Icc b T + Icc (-ε.val) ε.val ⊆ Icc (b - 1) (T + 1) := by
    rintro x ⟨u, hu, v, hv, rfl⟩
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hε]
  exact hconv.trans (Set.add_subset_add (hat_tsupport_subset hbt i)
    timeKernel_tsupport_subset) |>.trans hsum

private theorem ofSupportedSmooth_function_eq
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {φ ψ : PParabolic.Space n → ℝ} (h : φ = ψ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hd : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hd ht := by
  cases h
  rfl

private theorem ofSupportedSmooth_zero
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (0 : PParabolic.Space n → ℝ))
    (hc : HasCompactSupport (0 : PParabolic.Space n → ℝ))
    (hs : tsupport (0 : PParabolic.Space n → ℝ) ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) 0 hφ hc hs = 0 := by
  apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
  rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth,
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero]
  have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient
      (0 : PParabolic.Space n → ℝ) = 0 := by
    funext x
    apply PiLp.ext
    intro i
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient]
  simp [hgrad]

private theorem ofSupportedSmooth_eq_zero
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {φ : PParabolic.Space n → ℝ} (hφ0 : φ = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs = 0 := by
  have h0d : ContDiff ℝ (⊤ : ℕ∞) (0 : PParabolic.Space n → ℝ) := contDiff_const
  have h0c : HasCompactSupport (0 : PParabolic.Space n → ℝ) := by
    change IsCompact (tsupport (0 : PParabolic.Space n → ℝ))
    simp
  have h0s : tsupport (0 : PParabolic.Space n → ℝ) ⊆ D := by simp
  calc
    _ = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) 0 h0d h0c h0s :=
      ofSupportedSmooth_function_eq hφ0 hφ hc hs h0d h0c h0s
    _ = 0 := ofSupportedSmooth_zero h0d h0c h0s

private theorem hasCompactSupport_finset_sum {α X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommMonoid Y]
    (s : Finset α) (f : α → X → Y)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasCompactSupport.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hfa : HasCompactSupport (f a) := hf a (Finset.mem_insert_self a s)
      have hsum : HasCompactSupport (∑ i ∈ s, f i) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact HasCompactSupport.add hfa hsum

private theorem tsupport_finset_sum_subset {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (D : Set X)
    (hf : ∀ i ∈ s, tsupport (f i) ⊆ D) :
    tsupport (∑ i ∈ s, f i) ⊆ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      change tsupport (fun x => f a x + (∑ i ∈ s, f i) x) ⊆ D
      exact (tsupport_add (f a) (∑ i ∈ s, f i)).trans
        (Set.union_subset (hf a (Finset.mem_insert_self _ _))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private theorem ofSupportedSmooth_weighted_sum
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {α : Type*} (s : Finset α) (c : α → ℝ)
    (φ : α → PParabolic.Space n → ℝ)
    (hφd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hφs : ∀ i, tsupport (φ i) ⊆ D)
    (hsumD : ContDiff ℝ (⊤ : ℕ∞) (∑ i ∈ s, fun x => c i * φ i x))
    (hsumC : HasCompactSupport (∑ i ∈ s, fun x => c i * φ i x))
    (hsumS : tsupport (∑ i ∈ s, fun x => c i * φ i x) ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (∑ i ∈ s, fun x => c i * φ i x) hsumD hsumC hsumS =
      ∑ i ∈ s, c i • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i) (hφd i)
        (hφc i) (hφs i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hfun : (∑ i ∈ (∅ : Finset α), fun x : PParabolic.Space n => c i * φ i x) = 0 := by
        funext x
        simp
      have hzeroD : ContDiff ℝ (⊤ : ℕ∞) (0 : PParabolic.Space n → ℝ) := hfun ▸ hsumD
      have hzeroC : HasCompactSupport (0 : PParabolic.Space n → ℝ) := hfun ▸ hsumC
      have hzeroS : tsupport (0 : PParabolic.Space n → ℝ) ⊆ D := hfun ▸ hsumS
      calc
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            (∑ i ∈ (∅ : Finset α), fun x => c i * φ i x) hsumD hsumC hsumS =
          PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb) 0 hzeroD hzeroC hzeroS :=
          ofSupportedSmooth_function_eq hfun hsumD hsumC hsumS
            hzeroD hzeroC hzeroS
        _ = 0 := ofSupportedSmooth_zero hzeroD hzeroC hzeroS
        _ = ∑ i ∈ (∅ : Finset α), c i •
            PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i) (hφd i)
              (hφc i) (hφs i) := by simp
  | @insert a s ha ih =>
      have htermD : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => c a * φ a x) := by
        simpa only [smul_eq_mul] using (hφd a).const_smul (c a)
      have htermC : HasCompactSupport (fun x : PParabolic.Space n => c a * φ a x) :=
        (hφc a).mono' (by
          intro x hx
          apply subset_tsupport (φ a)
          apply Function.mem_support.mpr
          exact right_ne_zero_of_mul (Function.mem_support.mp hx))
      have htermS : tsupport (fun x : PParabolic.Space n => c a * φ a x) ⊆ D :=
        (tsupport_mul_subset_right
          (f := fun _ : PParabolic.Space n => c a) (g := φ a)).trans (hφs a)
      have htailD : ContDiff ℝ (⊤ : ℕ∞) (∑ i ∈ s, fun x => c i * φ i x) := by
        have hsumEq : (∑ i ∈ s, fun x : PParabolic.Space n => c i * φ i x) =
            fun x => ∑ i ∈ s, c i * φ i x := by
          funext x
          simp only [Finset.sum_apply]
        rw [hsumEq]
        apply ContDiff.sum
        intro i hi
        simpa only [smul_eq_mul] using (hφd i).const_smul (c i)
      have htailC : HasCompactSupport (∑ i ∈ s, fun x => c i * φ i x) :=
        hasCompactSupport_finset_sum s (fun i x => c i * φ i x) (by
          intro i hi
          exact (hφc i).mono' (by
            intro x hx
            apply subset_tsupport (φ i)
            apply Function.mem_support.mpr
            exact right_ne_zero_of_mul (Function.mem_support.mp hx)))
      have htailS : tsupport (∑ i ∈ s, fun x => c i * φ i x) ⊆ D :=
        tsupport_finset_sum_subset s (fun i x => c i * φ i x) D (by
          intro i hi
          exact (tsupport_mul_subset_right
            (f := fun _ : PParabolic.Space n => c i) (g := φ i)).trans (hφs i))
      have hfun :
          (∑ i ∈ insert a s, fun x : PParabolic.Space n => c i * φ i x) =
            (fun x => c a * φ a x) + (∑ i ∈ s, fun x => c i * φ i x) := by
        funext x
        simp [Finset.sum_insert, ha, Finset.sum_apply]
      have hcar := ofSupportedSmooth_function_eq
        (hn := hn) (p := p) (ho := ho) (hb := hb) hfun hsumD hsumC hsumS
        (htermD.add htailD) (htermC.add htailC)
        ((tsupport_add _ _).trans (Set.union_subset htermS htailS))
      calc
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            (∑ i ∈ insert a s, fun x => c i * φ i x) hsumD hsumC hsumS =
          PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            ((fun x => c a * φ a x) + (∑ i ∈ s, fun x => c i * φ i x))
            (htermD.add htailD) (htermC.add htailC)
            ((tsupport_add _ _).trans (Set.union_subset htermS htailS)) := hcar
        _ = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb)
              (fun x => c a * φ a x) htermD htermC htermS +
            PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb)
              (∑ i ∈ s, fun x => c i * φ i x) htailD htailC htailS :=
          PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_add _ _ htermD htailD htermC htailC htermS htailS
        _ = c a • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) (φ a) (hφd a)
              (hφc a) (hφs a) +
            ∑ i ∈ s, c i • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i) (hφd i)
              (hφc i) (hφs i) := by
          rw [PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth_smul (c a) (φ a) (hφd a) (hφc a) (hφs a)]
          rw [ih htailD htailC htailS]
        _ = ∑ i ∈ insert a s, c i •
            PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i) (hφd i)
              (hφc i) (hφs i) := by rw [Finset.sum_insert ha]

private theorem smoothedHat_nonneg {b T : ℝ} (hbt : b < T)
    {m : ℕ} (i : Fin (m + 1)) (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    0 ≤ smoothedHat hbt i ε t := by
  rw [smoothedHat,
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  apply integral_nonneg
  intro s
  exact mul_nonneg
    (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s)
    (hat_nonneg hbt i (t - s))

private theorem timeSmoothing_smul_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : {r : ℝ // 0 < r}) (f : ℝ → ℝ) (v : E) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
        (fun s => f s • v) t =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t • v := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral,
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  calc
    (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s •
        (f (t - s) • v)) =
      (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * f (t - s)) • v := by
        rw [show (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s •
            (f (t - s) • v)) =
          fun s => (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * f (t - s)) • v by
            funext s
            simp [smul_smul]]
        rw [integral_smul_const]
    _ = (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f (t - s)) • v := by
        congr 1

private theorem timeSmoothing_finset_sum {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α) (a : α → ℝ → ℝ) (q : α → E)
    (ha : ∀ i, Continuous (a i)) (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
        (fun t => ∑ i ∈ s, a i t • q i) t =
      ∑ i ∈ s, PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t • q i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  | @insert i s hi ih =>
      have htailC : Continuous (fun t => ∑ j ∈ s, a j t • q j) := by
        apply continuous_finsetSum
        intro j hj
        exact (ha j).smul continuous_const
      have htermC : Continuous (fun t => a i t • q i) := (ha i).smul continuous_const
      have hkernelC :=
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
      have hkernelS :=
        PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε
      have htermExists := hkernelS.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) hkernelC
        (htermC.locallyIntegrable (μ := volume)) t
      have htailExists := hkernelS.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) hkernelC
        (htailC.locallyIntegrable (μ := volume)) t
      have hfun : (fun t => ∑ j ∈ insert i s, a j t • q j) =
          (fun t => a i t • q i) + (fun t => ∑ j ∈ s, a j t • q j) := by
        funext t'
        simp [Finset.sum_insert, hi]
      calc
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
            (fun t => ∑ j ∈ insert i s, a j t • q j) t =
          PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
            ((fun t => a i t • q i) + (fun t => ∑ j ∈ s, a j t • q j)) t := by
              rw [hfun]
        _ = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
              (fun t => a i t • q i) t +
            PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
              (fun t => ∑ j ∈ s, a j t • q j) t := by
              change (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
                  ⋆[ContinuousLinearMap.lsmul ℝ (E := E) ℝ, volume]
                    ((fun t => a i t • q i) + (fun t => ∑ j ∈ s, a j t • q j))) t = _
              exact htermExists.distrib_add htailExists
        _ = ∑ j ∈ insert i s,
              PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a j) t • q j := by
              rw [timeSmoothing_smul_const, ih, Finset.sum_insert hi]

private theorem ofSupportedSmooth_timeSmoothed_sum
    {n m : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ)
    (a : Fin (m + 1) → ℝ → ℝ)
    (hφd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i.succ.castSucc))
    (hφc : ∀ i, HasCompactSupport (φ i.succ.castSucc))
    (hφs : ∀ i, tsupport (φ i.succ.castSucc) ⊆ D)
    (had : ∀ i, Continuous (a i)) (ε : {r : ℝ // 0 < r}) (t : ℝ)
    (r : PParabolic.Space n → ℝ)
    (hr : r = fun x => ∑ i : Fin (m + 1),
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
        φ i.succ.castSucc x)
    (hSliceD : ContDiff ℝ (⊤ : ℕ∞) r)
    (hSliceC : HasCompactSupport r) (hSliceS : tsupport r ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        r hSliceD hSliceC hSliceS =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
        (fun s => ∑ i : Fin (m + 1), a i s •
          PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
            (hφd i) (hφc i) (hφs i)) t := by
  classical
  have hsumD : ContDiff ℝ (⊤ : ℕ∞)
      (∑ i : Fin (m + 1), fun x : PParabolic.Space n =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
          φ i.succ.castSucc x) := by
    have hsumEq : (∑ i : Fin (m + 1), fun x : PParabolic.Space n =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
          φ i.succ.castSucc x) =
        fun x => ∑ i : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
          (a i) t * φ i.succ.castSucc x := by
      funext x
      simp only [Finset.sum_apply]
    rw [hsumEq]
    apply ContDiff.sum
    intro i hi
    exact (hφd i).const_smul
      (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t) |>.of_le
        (by norm_num)
  have hsumC : HasCompactSupport
      (∑ i : Fin (m + 1), fun x : PParabolic.Space n =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
          φ i.succ.castSucc x) := by
    apply hasCompactSupport_finset_sum
    intro i hi
    exact (hφc i).mono' (by
      intro x hx
      apply subset_tsupport (φ i.succ.castSucc)
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp hx))
  have hsumS : tsupport
      (∑ i : Fin (m + 1), fun x : PParabolic.Space n =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
          φ i.succ.castSucc x) ⊆ D := by
    apply tsupport_finset_sum_subset
    intro i hi
    exact (tsupport_mul_subset_right
      (f := fun _ : PParabolic.Space n =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t)
      (g := φ i.succ.castSucc)).trans (hφs i)
  have hfun : r =
      ∑ i : Fin (m + 1), fun x : PParabolic.Space n =>
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
          φ i.succ.castSucc x := by
    rw [hr]
    funext x
    simp [Finset.sum_apply]
  have hcar := ofSupportedSmooth_function_eq
    (hn := hn) (p := p) (ho := ho) (hb := hb) hfun hSliceD hSliceC hSliceS
    hsumD hsumC hsumS
  calc
    _ = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (∑ i : Fin (m + 1), fun x =>
            PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t *
              φ i.succ.castSucc x) hsumD hsumC hsumS := hcar
    _ = ∑ i : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
          (a i) t • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
            (hφd i) (hφc i) (hφs i) :=
          ofSupportedSmooth_weighted_sum Finset.univ
            (fun i => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (a i) t)
            (fun i => φ i.succ.castSucc) hφd hφc hφs hsumD hsumC hsumS
    _ = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε
          (fun s => ∑ i : Fin (m + 1), a i s •
            PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
              (hφd i) (hφc i) (hφs i)) t := by
          exact (timeSmoothing_finset_sum Finset.univ a
            (fun i => PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
              (hφd i) (hφc i) (hφs i)) had ε t).symm

private theorem ofSupportedSmooth_timeDerivative_sum
    {n m : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ)
    (a : Fin (m + 1) → ℝ → ℝ)
    (hφd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i.succ.castSucc))
    (hφc : ∀ i, HasCompactSupport (φ i.succ.castSucc))
    (hφs : ∀ i, tsupport (φ i.succ.castSucc) ⊆ D)
    (had : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i)) (t : ℝ)
    (r : PParabolic.Space n → ℝ)
    (hr : r = fun x => ∑ i : Fin (m + 1), deriv (a i) t * φ i.succ.castSucc x)
    (hrD : ContDiff ℝ (⊤ : ℕ∞) r) (hrC : HasCompactSupport r)
    (hrS : tsupport r ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) r hrD hrC hrS =
      deriv (fun s => ∑ i : Fin (m + 1), a i s •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
          (hφd i) (hφc i) (hφs i)) t := by
  classical
  have hsumD : ContDiff ℝ (⊤ : ℕ∞)
      (∑ i : Fin (m + 1), fun x : PParabolic.Space n => deriv (a i) t *
        φ i.succ.castSucc x) := by
    have hsumEq : (∑ i : Fin (m + 1), fun x : PParabolic.Space n => deriv (a i) t *
        φ i.succ.castSucc x) = fun x => ∑ i : Fin (m + 1), deriv (a i) t *
          φ i.succ.castSucc x := by
      funext x
      simp only [Finset.sum_apply]
    rw [hsumEq]
    apply ContDiff.sum
    intro i hi
    exact (hφd i).const_smul (deriv (a i) t) |>.of_le (by norm_num)
  have hsumC : HasCompactSupport
      (∑ i : Fin (m + 1), fun x : PParabolic.Space n => deriv (a i) t *
        φ i.succ.castSucc x) := by
    apply hasCompactSupport_finset_sum
    intro i hi
    exact (hφc i).mono' (by
      intro x hx
      apply subset_tsupport (φ i.succ.castSucc)
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp hx))
  have hsumS : tsupport
      (∑ i : Fin (m + 1), fun x : PParabolic.Space n => deriv (a i) t *
        φ i.succ.castSucc x) ⊆ D := by
    apply tsupport_finset_sum_subset
    intro i hi
    exact (tsupport_mul_subset_right
      (f := fun _ : PParabolic.Space n => deriv (a i) t)
      (g := φ i.succ.castSucc)).trans (hφs i)
  have hfun : r = ∑ i : Fin (m + 1), fun x : PParabolic.Space n =>
      deriv (a i) t * φ i.succ.castSucc x := by
    rw [hr]
    funext x
    simp only [Finset.sum_apply]
  have hcarEq := ofSupportedSmooth_function_eq
    (hn := hn) (p := p) (ho := ho) (hb := hb) hfun hrD hrC hrS hsumD hsumC hsumS
  have hcar : PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) r hrD hrC hrS =
      ∑ i : Fin (m + 1), deriv (a i) t •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
          (hφd i) (hφc i) (hφs i) := hcarEq.trans <|
    ofSupportedSmooth_weighted_sum Finset.univ
      (fun i => deriv (a i) t) (fun i => φ i.succ.castSucc)
      hφd hφc hφs hsumD hsumC hsumS
  have hsumDeriv' : HasDerivAt
      (∑ i : Fin (m + 1), fun s => a i s •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
          (hφd i) (hφc i) (hφs i))
      (∑ i : Fin (m + 1), deriv (a i) t •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
          (hφd i) (hφc i) (hφs i)) t := by
    apply HasDerivAt.sum
    intro i hi
    have hderiv := ((had i).differentiable (by norm_num) t).hasDerivAt
    simpa only [HasDerivAt.deriv hderiv] using hderiv.smul_const
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
        (hφd i) (hφc i) (hφs i))
  have hsumEq : (fun s => ∑ i : Fin (m + 1), a i s •
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
        (hφd i) (hφc i) (hφs i)) =
      ∑ i : Fin (m + 1), fun s => a i s •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
          (hφd i) (hφc i) (hφs i) := by
    funext s
    simp only [Finset.sum_apply]
  rw [← hsumEq] at hsumDeriv'
  have hsumDeriv := hsumDeriv'
  calc
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) r hrD hrC hrS =
      ∑ i : Fin (m + 1), deriv (a i) t •
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
          (hφd i) (hφc i) (hφs i) := hcar
    _ = deriv (fun s => ∑ i : Fin (m + 1), a i s •
          PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb) (φ i.succ.castSucc)
            (hφd i) (hφc i) (hφs i)) t := hsumDeriv.deriv.symm

private theorem smoothed_path_error_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} (hg : ContDiff ℝ 1 g)
    (hg' : ∀ t, deriv g t = g' t) (hgc : HasCompactSupport g)
    (hgU : UniformContinuous g) (hg'U : UniformContinuous g')
    (Q : ℕ → ℝ → E) (hQ : ∀ k, Continuous (Q k))
    (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k)
    (hclose : ∀ k t, ‖Q k t - g t‖ ≤ e k)
    (ε : ℕ → {r : ℝ // 0 < r})
    (hε : Tendsto (fun k => (ε k).val) atTop (𝓝 0))
    (he0 : Tendsto e atTop (𝓝 0))
    (he1 : Tendsto
      (fun k =>
        (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
          ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε k)) s‖) * e k) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ t,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
          (ε k) (Q k) t - g t‖ +
        ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
          (ε k) (Q k)) t - g' t‖ ≤ δ := by
  intro δ hδ
  let d := δ / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨ρg, hρg, hgs⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_pos_norm_timeSmoothing_sub_le hgU hd
  obtain ⟨ρg', hρg', hg's⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_pos_norm_timeSmoothing_sub_le hg'U hd
  have hεg : ∀ᶠ k in atTop, (ε k).val < ρg :=
    hε.eventually (Iio_mem_nhds hρg)
  have hεg' : ∀ᶠ k in atTop, (ε k).val < ρg' :=
    hε.eventually (Iio_mem_nhds hρg')
  have heSmall : ∀ᶠ k in atTop, e k < d :=
    he0.eventually (Iio_mem_nhds hd)
  have he1Small : ∀ᶠ k in atTop,
      (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
        ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
          (ε k)) s‖) * e k < d :=
    he1.eventually (Iio_mem_nhds hd)
  filter_upwards [hεg, hεg', heSmall, he1Small] with k hkε hkε' hke hke1
  intro t
  have hval := PParabolic.FunctionSpaces.Internal.Evolution.norm_timeSmoothing_sub_le_of_uniform_error
    (hQ k) hg.continuous (hclose k) (ε k) t
  have hderiv := PParabolic.FunctionSpaces.Internal.Evolution.norm_deriv_timeSmoothing_sub_target_le
    hg hg' hgc (hQ k) (e := e k) (he k) (hclose k) (ε k) t
  have hgs' : ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
      (ε k) g t - g t‖ ≤ d := hgs (ε k) hkε t
  have hg's' : ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
      (ε k) g' t - g' t‖ ≤ d := hg's (ε k) hkε' t
  have hvalUpper : e k +
      ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) g t - g t‖
        ≤ e k + d := by
    calc
      _ = ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
            (ε k) g t - g t‖ + e k := add_comm _ _
      _ ≤ d + e k := add_le_add_left hgs' _
      _ = e k + d := add_comm _ _
  have hderivUpper :
      (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
        ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
          (ε k)) s‖) * e k +
        ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
          (ε k) g' t - g' t‖ ≤
        (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
          ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε k)) s‖) * e k + d := by
    exact add_le_add_right hg's' _
  have heUpper : e k + d ≤ d + d := by
    calc
      e k + d = d + e k := add_comm _ _
      _ ≤ d + d := add_le_add_right hke.le d
  have he1Upper :
      (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
        ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
          (ε k)) s‖) * e k + d ≤ d + d := by
    calc
      _ = d + (‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
          ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε k)) s‖) * e k := add_comm _ _
      _ ≤ d + d := add_le_add_right hke1.le _
  calc
    _ ≤ (e k + ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
          (ε k) g t - g t‖) +
        ((‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
          ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε k)) s‖) * e k +
          ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing
            (ε k) g' t - g' t‖) :=
      add_le_add hval hderiv
    _ ≤ (e k + d) +
        ((‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
          ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε k)) s‖) * e k + d) :=
      add_le_add hvalUpper hderivUpper
    _ ≤ (d + d) + (d + d) :=
      add_le_add heUpper he1Upper
    _ = δ := by dsimp [d]; ring

private def jointTerm {n m : ℕ}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ)
    (i : Fin (m + 1)) : PParabolic.Space n × ℝ → ℝ := fun z =>
  a i z.2 * φ i.succ.castSucc z.1

/-- The finite hat sum omits the endpoint nodal values. -/
def nodalTensorSum {n m : ℕ}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ) :
    PParabolic.Space n × ℝ → ℝ :=
  ∑ i, fun z => a i z.2 * φ i.succ.castSucc z.1

private theorem joint_term_compact_support {n m : ℕ}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ)
    (i : Fin (m + 1)) (hφc : HasCompactSupport (φ i.succ.castSucc))
    (hac : HasCompactSupport (a i)) :
    HasCompactSupport (jointTerm φ a i) := by
  have hsub : tsupport (jointTerm φ a i) ⊆
      tsupport (φ i.succ.castSucc) ×ˢ tsupport (a i) := by
    intro z hz
    constructor
    · have hz' := (tsupport_mul_subset_right
        (f := fun z : PParabolic.Space n × ℝ => a i z.2)
        (g := fun z => φ i.succ.castSucc z.1)) hz
      exact (tsupport_comp_subset_preimage (φ i.succ.castSucc) continuous_fst) hz'
    · have hz' := (tsupport_mul_subset_left
        (f := fun z : PParabolic.Space n × ℝ => a i z.2)
        (g := fun z => φ i.succ.castSucc z.1)) hz
      exact (tsupport_comp_subset_preimage (a i) continuous_snd) hz'
  exact (hφc.isCompact.prod hac.isCompact).of_isClosed_subset
    (isClosed_tsupport _) hsub

private theorem joint_term_support_subset {n m : ℕ}
    (D : Set (PParabolic.Space n)) (J : Set ℝ)
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ)
    (i : Fin (m + 1)) (hφs : tsupport (φ i.succ.castSucc) ⊆ D)
    (has : tsupport (a i) ⊆ J) :
    tsupport (jointTerm φ a i) ⊆ D ×ˢ J := by
  intro z hz
  constructor
  · have hz' := (tsupport_mul_subset_right
      (f := fun z : PParabolic.Space n × ℝ => a i z.2)
      (g := fun z => φ i.succ.castSucc z.1)) hz
    exact hφs ((tsupport_comp_subset_preimage (φ i.succ.castSucc) continuous_fst) hz')
  · have hz' := (tsupport_mul_subset_left
      (f := fun z : PParabolic.Space n × ℝ => a i z.2)
      (g := fun z => φ i.succ.castSucc z.1)) hz
    exact has ((tsupport_comp_subset_preimage (a i) continuous_snd) hz')

private theorem joint_sum_contDiff {n m : ℕ}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i)) :
    ContDiff ℝ (⊤ : ℕ∞) (nodalTensorSum φ a) := by
  classical
  unfold nodalTensorSum
  have hsum_eq : (∑ i, fun z : PParabolic.Space n × ℝ =>
      a i z.2 * φ i.succ.castSucc z.1) =
      fun z => ∑ i, a i z.2 * φ i.succ.castSucc z.1 := by
    funext z
    simp only [Finset.sum_apply]
  rw [hsum_eq]
  apply ContDiff.sum
  intro i hi
  exact ((ha i).comp contDiff_snd).mul
    ((hφ (i.succ.castSucc)).comp contDiff_fst)

private theorem joint_sum_nonneg {n m : ℕ}
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ)
    (hφ : ∀ i x, 0 ≤ φ i x) (ha : ∀ i t, 0 ≤ a i t) :
    ∀ z, 0 ≤ nodalTensorSum φ a z := by
  classical
  intro z
  unfold nodalTensorSum
  rw [Finset.sum_apply]
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (ha i z.2) (hφ (i.succ.castSucc) z.1)

/-- Finite nonnegative supported smooth spatial nodes and smooth time
coefficients produce one jointly smooth, nonnegative function with compact
support in the specified space-time set. -/
theorem nonneg_nodal_tensor_sum_and_support {n m : ℕ}
    (D : Set (PParabolic.Space n)) (J : Set ℝ)
    (φ : Fin (m + 3) → PParabolic.Space n → ℝ) (a : Fin (m + 1) → ℝ → ℝ)
    (hφd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
    (hφc : ∀ j, HasCompactSupport (φ j))
    (hφs : ∀ j, tsupport (φ j) ⊆ D)
    (hφn : ∀ j x, 0 ≤ φ j x)
    (had : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (hac : ∀ i, HasCompactSupport (a i))
    (has : ∀ i, tsupport (a i) ⊆ J)
    (han : ∀ i t, 0 ≤ a i t) :
    ContDiff ℝ (⊤ : ℕ∞) (nodalTensorSum φ a) ∧
      HasCompactSupport (nodalTensorSum φ a) ∧
      tsupport (nodalTensorSum φ a) ⊆ D ×ˢ J ∧
      ∀ z, 0 ≤ nodalTensorSum φ a z := by
  refine ⟨joint_sum_contDiff φ a hφd ?_, ?_, ?_,
    joint_sum_nonneg φ a hφn han⟩
  · intro i
    exact had i
  · unfold nodalTensorSum
    apply hasCompactSupport_finset_sum
    intro i hi
    exact joint_term_compact_support φ a i (hφc _) (hac _)
  · unfold nodalTensorSum
    apply tsupport_finset_sum_subset
    intro i hi
    exact joint_term_support_subset D J φ a i (hφs _) (has _)

private def hatPath {b T : ℝ} (hbt : b < T)
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Fin (m + 3) → E) : ℝ → E :=
  fun t => ∑ i : Fin (m + 1),
    hat hbt i t • q i.succ.castSucc

private theorem hat_path_continuous {b T : ℝ} (hbt : b < T)
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Fin (m + 3) → E) :
    Continuous (hatPath hbt q) := by
  unfold hatPath
  apply continuous_finsetSum
  intro i hi
  exact (hat_continuous hbt i).smul continuous_const

private theorem hat_path_interpolant_eq {b T : ℝ}
    (hbt : b < T) {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : Fin (m + 3) → E)
    (hq0 : q 0 = 0) (hqT : q (Fin.last (m + 2)) = 0)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    hatPath hbt q t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (by omega) q t := by
  exact hat_interpolant_eq hbt q hq0 hqT t

private theorem hat_path_zero_outside {b T : ℝ} (hbt : b < T)
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Fin (m + 3) → E) {t : ℝ} (ht : t ∉ Icc b T) :
    hatPath hbt q t = 0 := by
  unfold hatPath
  rw [Finset.sum_eq_zero]
  intro i hi
  have hhat : hat hbt i t = 0 := by
    by_contra hne
    exact ht (hat_support_subset hbt i
      (Function.mem_support.mpr hne))
  simp [hhat]

private theorem hat_path_endpoints {b T : ℝ} (hbt : b < T)
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Fin (m + 3) → E)
    (hq0 : q 0 = 0) (hqT : q (Fin.last (m + 2)) = 0) :
    hatPath hbt q b = 0 ∧
      hatPath hbt q T = 0 := by
  have hK : 0 < m + 2 := by omega
  constructor
  · calc
      hatPath hbt q b =
          hatPath hbt q
            (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val := by simp
      _ = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q
            (PParabolic.FunctionSpaces.Evolution.initialTime hbt) :=
        hat_path_interpolant_eq hbt q hq0 hqT _
      _ = q 0 := PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_initial hbt hK q
      _ = 0 := hq0
  · calc
      hatPath hbt q T =
          hatPath hbt q
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt).val := by simp
      _ = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK q
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) :=
        hat_path_interpolant_eq hbt q hq0 hqT _
      _ = q (Fin.last (m + 2)) := by
        simp [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_terminal]
      _ = 0 := hqT

private theorem hat_path_uniform_error {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b T η : ℝ} (hbt : b < T)
    (hη : 0 ≤ η)
    (g g' : ℝ → E) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hwindow : tsupport g ⊆ Ioo b T)
    {m : ℕ} (q : Fin (m + 3) → E)
    (hq0 : q 0 = 0) (hqT : q (Fin.last (m + 2)) = 0)
    (hq : ∀ j, ‖q j -
      g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (by omega) j).val‖ ≤ η) :
    ∀ t, ‖hatPath hbt q t - g t‖ ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) *
        PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g' + η := by
  have hgzero (t : ℝ) (ht : t ∉ Ioo b T) : g t = 0 := by
    by_contra hne
    have htmem : t ∈ Function.support g := Function.mem_support.mpr hne
    exact ht (hwindow (subset_tsupport g htmem))
  have hpoly := PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_sub_le_and_slope_error_le hbt
    (by omega : 0 < m + 2) g g' hg hg' q hq
  have hM0 : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g' := by
    unfold PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound
    apply Real.sSup_nonneg
    rintro x ⟨s, hs, rfl⟩
    exact norm_nonneg _
  have hstep0 : 0 ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (by omega)).le
  have herr0 : 0 ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) *
          PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g' + η :=
    add_nonneg (mul_nonneg hstep0 hM0) hη
  intro t
  by_cases ht : t ∈ Ioo b T
  · let tt : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨t, ht.1, ht.2⟩
    have hpath : hatPath hbt q t =
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (by omega) q
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed tt) := by
      simpa using hat_path_interpolant_eq hbt q hq0 hqT
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed tt)
    rw [hpath]
    exact hpoly tt |>.1
  · by_cases htb : t = b
    · subst t
      rw [(hat_path_endpoints hbt q hq0 hqT).1,
        hgzero b (by simp)]
      simpa using herr0
    · by_cases htT : t = T
      · subst t
        rw [(hat_path_endpoints hbt q hq0 hqT).2,
          hgzero T (by simp)]
        simpa using herr0
      · have hout : t ∉ Icc b T := by
          intro htcc
          exact ht ⟨lt_of_le_of_ne htcc.1 (Ne.symm htb),
            lt_of_le_of_ne htcc.2 htT⟩
        rw [hat_path_zero_outside hbt q hout, hgzero t ht]
        simpa using herr0

private theorem exists_time_window {E : Type*} [TopologicalSpace E]
    [Zero E] {g : ℝ → E} (hgc : HasCompactSupport g) :
    ∃ b T : ℝ, b < T ∧ tsupport g ⊆ Ioo b T := by
  obtain ⟨R, hR, hball⟩ := hgc.isBounded.subset_ball_lt 1 (0 : ℝ)
  refine ⟨-(R + 1), R + 1, by linarith, ?_⟩
  intro t ht
  have htball : t ∈ Metric.ball (0 : ℝ) R := hball ht
  rw [Real.ball_eq_Ioo] at htball
  constructor <;> linarith [htball.1, htball.2]

private theorem uniformContinuous_of_compactSupport {E : Type*}
    [UniformSpace E] [Zero E]
    {f : ℝ → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    UniformContinuous f := by
  let fc : CompactlySupportedContinuousMap ℝ E :=
    ⟨⟨f, hf⟩, hfc⟩
  exact CompactlySupportedContinuousMapClass.uniformContinuous fc

private theorem uniformStep_tendsto_zero {b T : ℝ} :
    Tendsto
      (fun m : ℕ =>
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2))
      atTop (𝓝 0) := by
  simpa [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep,
    Function.comp_def, Nat.cast_add]
    using (tendsto_const_div_atTop_nhds_zero_nat (T - b)).comp
      (tendsto_add_atTop_nat 2)

private theorem scalarFiniteSum_hasCompactSupport {α X : Type*}
    [TopologicalSpace X] (s : Finset α) (c : α → ℝ) (f : α → X → ℝ)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, c i * f i x) := by
  have hsum : (fun x => ∑ i ∈ s, c i * f i x) =
      ∑ i ∈ s, fun x => c i * f i x := by
    funext x
    simp
  rw [hsum]
  apply hasCompactSupport_finset_sum
  intro i hi
  exact (hf i hi).mono' (by
    intro x hx
    apply subset_tsupport (f i)
    apply Function.mem_support.mpr
    exact right_ne_zero_of_mul (Function.mem_support.mp hx))

private theorem scalarFiniteSum_tsupport_subset {α X : Type*}
    [TopologicalSpace X] (s : Finset α) (c : α → ℝ) (f : α → X → ℝ)
    (D : Set X) (hf : ∀ i ∈ s, tsupport (f i) ⊆ D) :
    tsupport (fun x => ∑ i ∈ s, c i * f i x) ⊆ D := by
  have hsum : (fun x => ∑ i ∈ s, c i * f i x) =
      ∑ i ∈ s, fun x => c i * f i x := by
    funext x
    simp
  rw [hsum]
  apply tsupport_finset_sum_subset
  intro i hi
  exact (tsupport_mul_subset_right
    (f := fun _ : X => c i) (g := f i)).trans (hf i hi)

/-- Convolve the positive polygon paths to obtain one jointly smooth
nonnegative sequence with a common compact time support and uniform value and
derivative convergence in the gradient-norm Dirichlet space. -/
theorem exists_nonneg_smooth_path_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (g g' : ℝ → PParabolic.FunctionSpaces.DirichletSpace
      hn p D.geometry.1 D.geometry.2.2.1)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hgc : HasCompactSupport g) (hg' : Continuous g')
    (hpos : ∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ ((g t).scalarLp : PParabolic.Space n → ℝ) x) :
    ∃ J : Set ℝ, IsCompact J ∧
    ∃ r : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (r k) ∧ HasCompactSupport (r k) ∧
        tsupport (r k) ⊆ D.carrier ×ˢ J ∧ ∀ z, 0 ≤ r k z) ∧
      ∃ u du : ℕ → ℝ →
          PParabolic.FunctionSpaces.DirichletSpace
            hn p D.geometry.1 D.geometry.2.2.1,
        (∀ k t, ∃ (hd : ContDiff ℝ (⊤ : ℕ∞) (fun x => r k (x, t)))
          (hc : HasCompactSupport (fun x => r k (x, t)))
          (hs : tsupport (fun x => r k (x, t)) ⊆ D.carrier),
          u k t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := D.geometry.1)
            (hb := D.geometry.2.2.1) (fun x => r k (x, t)) hd hc hs) ∧
        (∀ k t, ∃ (hd : ContDiff ℝ (⊤ : ℕ∞)
              (fun x => deriv (fun s => r k (x, s)) t))
          (hc : HasCompactSupport
              (fun x => deriv (fun s => r k (x, s)) t))
          (hs : tsupport
              (fun x => deriv (fun s => r k (x, s)) t) ⊆ D.carrier),
          du k t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := D.geometry.1)
            (hb := D.geometry.2.2.1)
            (fun x => deriv (fun s => r k (x, s)) t) hd hc hs) ∧
        ∀ δ > 0, ∀ᶠ k in atTop, ∀ t,
          ‖u k t - g t‖ + ‖du k t - g' t‖ ≤ δ := by
  classical
  let E := PParabolic.FunctionSpaces.DirichletSpace
    hn p D.geometry.1 D.geometry.2.2.1
  obtain ⟨b, T, hbt, hwindow⟩ := exists_time_window hgc
  have hgzero (t : ℝ) (ht : t ∉ Ioo b T) : g t = 0 := by
    by_contra hne
    have htmem : t ∈ Function.support g := Function.mem_support.mpr hne
    exact ht (hwindow (subset_tsupport g htmem))
  have hderiv : deriv g = g' := funext fun t => (hg t).deriv
  have hgCD : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hg t).differentiableAt,
      by rw [hderiv]; exact hg'⟩
  have hg'c : HasCompactSupport g' := by
    rw [← hderiv]
    exact hgc.deriv
  have hgU : UniformContinuous g :=
    uniformContinuous_of_compactSupport hgCD.continuous hgc
  have hg'U : UniformContinuous g' :=
    uniformContinuous_of_compactSupport hg' hg'c
  let ε : ℕ → {r : ℝ // 0 < r} := fun k =>
    ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
  have hε : Tendsto (fun k => (ε k).val) atTop (𝓝 0) := by
    simpa only [ε, one_div, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let A : ℕ → ℝ := fun k =>
    ‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ *
      ∫ s, ‖deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
        (ε k)) s‖
  have hA0 (k : ℕ) : 0 ≤ A k := by
    dsimp [A]
    have hn : 0 ≤ ‖ContinuousLinearMap.lsmul ℝ (E := E) ℝ‖ := by
      positivity
    exact mul_nonneg hn (integral_nonneg fun _ => abs_nonneg _)
  let err : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ / (A k + 1)
  have herr0 (k : ℕ) : 0 < err k := by
    dsimp [err]
    exact div_pos (by positivity) (by linarith [hA0 k])
  have herr_le (k : ℕ) : err k ≤ ((k : ℝ) + 1)⁻¹ := by
    dsimp [err]
    apply (div_le_iff₀ (by linarith [hA0 k])).2
    have hx : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    nlinarith [hA0 k]
  have hAerr_le (k : ℕ) : A k * err k ≤ ((k : ℝ) + 1)⁻¹ := by
    have hfrac : A k / (A k + 1) ≤ 1 := by
      apply (div_le_iff₀ (by linarith [hA0 k])).2
      nlinarith [hA0 k]
    calc
      A k * err k = (A k / (A k + 1)) * ((k : ℝ) + 1)⁻¹ := by
        dsimp [err]
        ring
      _ ≤ 1 * ((k : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ((k : ℝ) + 1)⁻¹ := by ring
  have herrT : Tendsto err atTop (𝓝 0) :=
    squeeze_zero (fun k => (le_of_lt (herr0 k))) herr_le
      (by simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hAerrT : Tendsto (fun k => A k * err k) atTop (𝓝 0) :=
    squeeze_zero (fun k => mul_nonneg (hA0 k) (le_of_lt (herr0 k)))
      hAerr_le (by simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let M := PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound b T g'
  have hM0 : 0 ≤ M := by
    dsimp [M, PParabolic.FunctionSpaces.Internal.Evolution.affineApproxDerivBound]
    apply Real.sSup_nonneg
    rintro x ⟨s, hs, rfl⟩
    exact norm_nonneg _
  let nodal : ℕ → ℝ := fun k => min 1 (err k / 2)
  have hnodal_pos (k : ℕ) : 0 < nodal k := by
    dsimp [nodal]
    positivity
  have hnodal_sq (k : ℕ) : nodal k ^ 2 ≤ err k / 2 := by
    have h₁ : nodal k ≤ 1 := min_le_left _ _
    have h₂ : nodal k ≤ err k / 2 := min_le_right _ _
    have h₀ : 0 ≤ nodal k := (hnodal_pos k).le
    nlinarith
  have hmesh_exists (k : ℕ) : ∃ m : ℕ,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) <
        err k / (2 * (M + 1)) := by
    have hthreshold : 0 < err k / (2 * (M + 1)) := by
      positivity
    have hev : ∀ᶠ m : ℕ in atTop,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (m + 2) <
          err k / (2 * (M + 1)) :=
      (uniformStep_tendsto_zero (b := b) (T := T)).eventually
        (Iio_mem_nhds hthreshold)
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hev
    exact ⟨m, hm m le_rfl⟩
  choose mesh hmesh using hmesh_exists
  have hstepM (k : ℕ) :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (mesh k + 2) * M ≤
        err k / 2 := by
    have hstep := (hmesh k).le
    have hthreshold : 0 < 2 * (M + 1) := by positivity
    have hratio : M / (M + 1) ≤ 1 := by
      apply (div_le_iff₀ (by linarith [hM0])).2
      nlinarith [hM0]
    calc
      _ ≤ (err k / (2 * (M + 1))) * M :=
        mul_le_mul_of_nonneg_right hstep hM0
      _ = err k / 2 * (M / (M + 1)) := by
        field_simp [ne_of_gt (show 0 < M + 1 by linarith [hM0])]
      _ ≤ err k / 2 :=
        (mul_le_mul_of_nonneg_left hratio
          (by positivity : 0 ≤ err k / 2)).trans_eq (by ring)
  let nodes : (k : ℕ) → Fin (mesh k + 3) → E := fun k j =>
    g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (by omega) j).val
  have hnodes_left (k : ℕ) : nodes k 0 = 0 := by
    change g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt
      (by omega) (0 : Fin (mesh k + 3))).val = 0
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero]
    exact hgzero b (by simp)
  have hnodes_right (k : ℕ) : nodes k (Fin.last (mesh k + 2)) = 0 := by
    change g (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt
      (by omega) (Fin.last (mesh k + 2))).val = 0
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last]
    exact hgzero T (by simp)
  have hselection (k : ℕ) :
      ∃ (φ : Fin (mesh k + 3) → PParabolic.Space n → ℝ)
        (hd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
        (hc : ∀ j, HasCompactSupport (φ j))
        (hs : ∀ j, tsupport (φ j) ⊆ D.carrier),
        (∀ j x, 0 ≤ φ j x) ∧
        (∀ j, ‖PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (φ j) (hd j) (hc j) (hs j) - nodes k j‖ ≤ nodal k ^ 2) ∧
        φ 0 = 0 ∧ φ (Fin.last (mesh k + 2)) = 0 := by
    -- The nodal approximation returns the precise proof witnesses used to define each carrier.
    obtain ⟨φ, hd, hc, hs, hφn, hφclose, hφleft, hφright⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_nonneg_supportedSmooth_nodal_approximation hn p hp D (mesh k + 2)
        (nodes k) (fun j => hpos _) (hnodes_left k) (hnodes_right k)
        (nodal k) (hnodal_pos k)
    exact ⟨φ, hd, hc, hs, hφn, hφclose, hφleft, hφright⟩
  choose φ hφd hφc hφs hφprops using hselection
  let q : (k : ℕ) → Fin (mesh k + 3) → E := fun k j =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (φ k j) (hφd k j) (hφc k j) (hφs k j)
  have hqleft (k : ℕ) : q k 0 = 0 := by
    dsimp [q]
    exact ofSupportedSmooth_eq_zero (hφprops k).2.2.1
      (hφd k 0) (hφc k 0) (hφs k 0)
  have hqright (k : ℕ) : q k (Fin.last (mesh k + 2)) = 0 := by
    dsimp [q]
    exact ofSupportedSmooth_eq_zero (hφprops k).2.2.2
      (hφd k _) (hφc k _) (hφs k _)
  let Q : (k : ℕ) → ℝ → E := fun k =>
    hatPath hbt (q k)
  have hQcont (k : ℕ) : Continuous (Q k) :=
    hat_path_continuous hbt (q k)
  have hQclose (k : ℕ) (t : ℝ) : ‖Q k t - g t‖ ≤ err k := by
    have hpoly := hat_path_uniform_error hbt
      (sq_nonneg (nodal k)) g g' hg hg' hwindow (q k)
      (hqleft k) (hqright k) (fun j => (hφprops k).2.1 j)
    calc
      ‖Q k t - g t‖ ≤
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (mesh k + 2) * M +
          nodal k ^ 2 := by
            exact hpoly t
      _ ≤ err k / 2 + err k / 2 := add_le_add (hstepM k) (hnodal_sq k)
      _ = err k := by ring

  let hats : (k : ℕ) → Fin (mesh k + 1) → ℝ → ℝ := fun k i =>
    hat hbt i
  let coeff : (k : ℕ) → Fin (mesh k + 1) → ℝ → ℝ := fun k i =>
    smoothedHat hbt i (ε k)
  let J : Set ℝ := Icc (b - 1) (T + 1)
  let r : ℕ → PParabolic.Space n × ℝ → ℝ := fun k =>
    nodalTensorSum (φ k) (coeff k)
  have hεle (k : ℕ) : (ε k).val ≤ 1 := by
    change ((k : ℝ) + 1)⁻¹ ≤ 1
    have hkN : 1 ≤ k + 1 := by omega
    have hk : 1 ≤ (k : ℝ) + 1 := by exact_mod_cast hkN
    exact (inv_le_one₀ (by positivity)).2 hk
  have hrprops (k : ℕ) :
      ContDiff ℝ (⊤ : ℕ∞) (r k) ∧ HasCompactSupport (r k) ∧
        tsupport (r k) ⊆ D.carrier ×ˢ J ∧ ∀ z, 0 ≤ r k z := by
    have hsum := nonneg_nodal_tensor_sum_and_support D.carrier J
      (φ k) (coeff k) (hφd k) (hφc k) (hφs k)
      (fun j x => (hφprops k).1 j x)
      (fun i => smoothedHat_contDiff hbt i (ε k))
      (fun i => smoothedHat_hasCompactSupport hbt i (ε k))
      (fun i => smoothedHat_tsupport_subset hbt i (ε k) (hεle k))
      (fun i t => smoothedHat_nonneg hbt i (ε k) t)
    simpa only [r, coeff, J] using hsum
  let u : ℕ → ℝ → E := fun k t =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) (Q k) t
  let du : ℕ → ℝ → E := fun k t =>
    deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) (Q k)) t
  have hconv := smoothed_path_error_tendsto hgCD
    (fun t => (hg t).deriv) hgc hgU hg'U Q
    hQcont err (fun k => le_of_lt (herr0 k)) hQclose ε hε herrT hAerrT
  have hslice_eq (k : ℕ) (t : ℝ) :
      (fun x : PParabolic.Space n => r k (x, t)) =
        fun x => ∑ i : Fin (mesh k + 1), coeff k i t *
          φ k i.succ.castSucc x := by
    funext x
    simp [r, nodalTensorSum, coeff]
  have hsliceD (k : ℕ) (t : ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => r k (x, t)) := by
    exact (hrprops k).1.comp (contDiff_id.prodMk contDiff_const)
  have hsliceC (k : ℕ) (t : ℝ) :
      HasCompactSupport (fun x : PParabolic.Space n => r k (x, t)) := by
    rw [hslice_eq k t]
    exact scalarFiniteSum_hasCompactSupport Finset.univ
      (fun i : Fin (mesh k + 1) => coeff k i t)
      (fun i => φ k i.succ.castSucc)
      (fun i hi => hφc k (i.succ.castSucc))
  have hsliceS (k : ℕ) (t : ℝ) :
      tsupport (fun x : PParabolic.Space n => r k (x, t)) ⊆ D.carrier := by
    rw [hslice_eq k t]
    exact scalarFiniteSum_tsupport_subset Finset.univ
      (fun i : Fin (mesh k + 1) => coeff k i t)
      (fun i => φ k i.succ.castSucc) D.carrier
      (fun i hi => hφs k (i.succ.castSucc))

  refine ⟨J, ?_, r, ?_, u, du, ?_, ?_, ?_⟩
  · exact isCompact_Icc
  · intro k
    exact hrprops k
  · intro k t
    let s : PParabolic.Space n → ℝ := fun x => r k (x, t)
    refine ⟨hsliceD k t, hsliceC k t, hsliceS k t, ?_⟩
    change u k t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      s (hsliceD k t) (hsliceC k t) (hsliceS k t)
    symm
    exact ofSupportedSmooth_timeSmoothed_sum
      (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1) (φ k) (hats k)
      (fun i => hφd k (i.succ.castSucc))
      (fun i => hφc k (i.succ.castSucc))
      (fun i => hφs k (i.succ.castSucc))
      (fun i => hat_continuous hbt i) (ε k) t s
      (by
        dsimp [s]
        rw [hslice_eq k t]
        simp [coeff, hats, smoothedHat])
      (hsliceD k t) (hsliceC k t) (hsliceS k t)
  · intro k t
    let d : PParabolic.Space n → ℝ := fun x => deriv (fun s => r k (x, s)) t
    have hderiv_slice_eq : d = fun x =>
        ∑ i : Fin (mesh k + 1), deriv (coeff k i) t * φ k i.succ.castSucc x := by
      funext x
      have hfun : (fun s => r k (x, s)) = fun s =>
          ∑ i : Fin (mesh k + 1), coeff k i s * φ k i.succ.castSucc x := by
        funext s
        simp [r, nodalTensorSum, coeff]
      change deriv (fun s => r k (x, s)) t = _
      rw [hfun]
      have hsumfun : (fun s => ∑ i : Fin (mesh k + 1), coeff k i s *
          φ k i.succ.castSucc x) =
          ∑ i : Fin (mesh k + 1), fun s => coeff k i s *
            φ k i.succ.castSucc x := by
        funext s
        simp
      have hsum : HasDerivAt
          (∑ i : Fin (mesh k + 1), fun s => coeff k i s *
            φ k i.succ.castSucc x)
          (∑ i : Fin (mesh k + 1), deriv (coeff k i) t *
            φ k i.succ.castSucc x) t := by
        apply HasDerivAt.sum
        intro i hi
        have hcoeffCD : ContDiff ℝ (⊤ : ℕ∞) (coeff k i) :=
          smoothedHat_contDiff hbt i (ε k)
        have hi' := (hcoeffCD.differentiable (by norm_num) t).hasDerivAt
        simpa only [HasDerivAt.deriv hi'] using
          hi'.mul_const (φ k i.succ.castSucc x)
      rw [hsumfun]
      exact hsum.deriv
    have hderivD : ContDiff ℝ (⊤ : ℕ∞) d := by
      rw [hderiv_slice_eq]
      apply ContDiff.sum
      intro i hi
      exact (hφd k (i.succ.castSucc)).const_smul (deriv (coeff k i) t) |>.of_le
        (by norm_num)
    have hderivC : HasCompactSupport d := by
      rw [hderiv_slice_eq]
      exact scalarFiniteSum_hasCompactSupport Finset.univ
        (fun i : Fin (mesh k + 1) => deriv (coeff k i) t)
        (fun i => φ k i.succ.castSucc)
        (fun i hi => hφc k (i.succ.castSucc))
    have hderivS : tsupport d ⊆ D.carrier := by
      rw [hderiv_slice_eq]
      exact scalarFiniteSum_tsupport_subset Finset.univ
        (fun i : Fin (mesh k + 1) => deriv (coeff k i) t)
        (fun i => φ k i.succ.castSucc) D.carrier
        (fun i hi => hφs k (i.succ.castSucc))
    refine ⟨hderivD, hderivC, hderivS, ?_⟩
    change du k t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      d hderivD hderivC hderivS
    symm
    have hcar := ofSupportedSmooth_timeDerivative_sum
      (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (φ k) (coeff k) (fun i => hφd k (i.succ.castSucc))
      (fun i => hφc k (i.succ.castSucc)) (fun i => hφs k (i.succ.castSucc))
      (fun i => smoothedHat_contDiff hbt i (ε k)) t d
      hderiv_slice_eq hderivD hderivC hderivS
    have hvecEq : (fun s => ∑ i : Fin (mesh k + 1), coeff k i s •
        q k i.succ.castSucc) =
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) (Q k) := by
      funext s
      calc
        _ = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k)
            (fun u => ∑ i : Fin (mesh k + 1), hats k i u • q k i.succ.castSucc) s := by
              simpa [coeff, smoothedHat] using
                (timeSmoothing_finset_sum Finset.univ (hats k)
                  (fun i => q k i.succ.castSucc)
                  (fun i => hat_continuous hbt i) (ε k) s).symm
        _ = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) (Q k) s := by
          congr 1
    have hderivEq := congrArg (fun f : ℝ → E => deriv f t) hvecEq
    exact hcar.trans hderivEq
  · exact hconv

end PParabolic.FunctionSpaces.DirichletSpace

end
