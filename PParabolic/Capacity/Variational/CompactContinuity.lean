/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.VariationalCapacity
import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Capacity.Capacity.SmoothTestDuality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Scaling, monotonicity, and decreasing-sequence continuity for the literal
smooth variational capacity on a reference continuation. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private theorem compact_sequence_eventually_subset_open {n : ℕ}
    (Kj : ℕ → Set (PParabolic.Space n × ℝ))
    (hKj : ∀ j, IsCompact (Kj j)) (hdec : Antitone Kj)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hsub : ∀ j, Kj j ⊆ S)
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hKO : (⋂ j, Kj j) ⊆ O) :
    ∃ N : ℕ, ∀ j, N ≤ j → Kj j ⊆ O := by
  classical
  let T := S \ O
  have hTclosed : IsClosed T := by
    dsimp [T]
    exact hS.isClosed.inter hO.isClosed_compl
  have hTcompact : IsCompact T := hS.of_isClosed_subset hTclosed Set.sdiff_subset
  have hcover : T ⊆ ⋃ i, (Kj i)ᶜ := by
    intro z hz
    have hznot : z ∉ ⋂ j, Kj j := by
      intro hzK
      exact hz.2 (hKO hzK)
    obtain ⟨i, hi⟩ := not_forall.mp (by simpa only [Set.mem_iInter] using hznot)
    exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩
  obtain ⟨I, hI⟩ := hTcompact.elim_finite_subcover
    (fun i => (Kj i)ᶜ) (fun i => (hKj i).isClosed.isOpen_compl) hcover
  refine ⟨I.sup id, ?_⟩
  intro j hNj z hzj
  by_cases hzO : z ∈ O
  · exact hzO
  · have hzT : z ∈ T := ⟨hsub j hzj, hzO⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hzT)
    obtain ⟨hiI, hiz⟩ := Set.mem_iUnion.mp hi
    have hnoti : z ∉ Kj i := by simpa using hiz
    have hij : i ≤ j := (Finset.le_sup (f := id) hiI).trans hNj
    exact False.elim (hnoti (hdec hij hzj))

/-- Scaling a smooth variational test by a factor at least one multiplies its
literal gradient and dual cost by at most the corresponding power. -/
theorem variationalTestCost_const_smul_le {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hp : 2 < p.val) (a : ℝ) (ha : 1 ≤ a) :
    ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        (a • φ) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val) ≤
      ENNReal.ofReal (a ^ p.val) * ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val) := by
  let U := PParabolic.GeneralReference.continuation D b
  let μ := volume.restrict U
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
  let A := ENNReal.ofReal a
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hA : 1 ≤ A := by
    simpa [A] using (ENNReal.ofReal_le_ofReal ha)
  have hgrad (z : PParabolic.Space n × ℝ) :
      ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val =
        A ^ p.val *
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
    rw [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient_const_smul a φ hφ z, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha0]
    calc
      ENNReal.ofReal
          (a * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖) ^ p.val =
        ENNReal.ofReal
          ((a * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖) ^ p.val) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg ha0 (norm_nonneg _)) p.pos.le]
      _ = ENNReal.ofReal (a ^ p.val *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) := by
            rw [Real.mul_rpow ha0 (norm_nonneg _)]
      _ = ENNReal.ofReal (a ^ p.val) *
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha0 _),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
      _ = A ^ p.val *
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
            rw [ENNReal.ofReal_rpow_of_nonneg ha0 p.pos.le,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hgradCost :
      (∫⁻ z in U,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val) =
      A ^ p.val *
        (∫⁻ z in U,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) := by
    change (∫⁻ z, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val ∂μ) = _
    calc
      _ = ∫⁻ z, A ^ p.val *
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val ∂μ := by
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall hgrad
      _ = A ^ p.val * (∫⁻ z,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val ∂μ) := by
          have hcoeff : A ^ p.val ≠ (⊤ : ℝ≥0∞) := by
            simpa [A] using
              (ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top)
          rw [lintegral_const_mul' _ _ hcoeff]
  let S : ℝ≥0∞ := ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in U,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hdualSup :
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in U,
          (a • φ) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) =
        A * S := by
    calc
      _ = ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
          A * ENNReal.ofReal |∫ z in U,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z| := by
          apply iSup_congr
          intro ψ
          have _hintegrable := PParabolic.Capacity.Internal.Capacity.integrable_smooth_test_mul_time_derivative
            D b φ ψ.val hφ hcφ ψ.property.1
          have hpair : (∫ z in U,
              (a • φ) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) =
              a * (∫ z in U,
                φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) := by
            change (∫ z, (a • φ) z *
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂μ) = _
            calc
              _ = ∫ z, a • (φ z *
                  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) ∂μ := by
                  congr 1
                  funext z
                  change a * φ z *
                    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z = _
                  ring
              _ = _ := by
                  rw [integral_smul]
                  change a * (∫ z, φ z *
                    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂μ) = _
                  rfl
          rw [hpair, abs_mul, abs_of_nonneg ha0, ENNReal.ofReal_mul ha0]
      _ = A * S := by
          rw [ENNReal.mul_iSup]
  have hdualp : p.dual.val ≤ p.val := by
    rw [PParabolic.Exponent.dual_val, p.real_holder_conjugate.conjugate_eq]
    apply (div_le_iff₀ (sub_pos.mpr p.one_lt)).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ p.val)
      (by linarith : 0 ≤ p.val - 2)]
  have hdualExp : A ^ p.dual.val ≤ A ^ p.val :=
    ENNReal.rpow_le_rpow_of_exponent_le hA hdualp
  change (∫⁻ z in U,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val) +
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in U,
          (a • φ) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
        p.dual.val ≤ _
  rw [hgradCost, hdualSup, ENNReal.mul_rpow_of_nonneg A S p.dual.pos.le]
  calc
    A ^ p.val * (∫⁻ z in U,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
      A ^ p.dual.val * S ^ p.dual.val ≤
      A ^ p.val * (∫⁻ z in U,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
        A ^ p.val * S ^ p.dual.val := by
          apply add_le_add
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_right hdualExp bot_le
    _ = A ^ p.val * ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val) := by
          simp [S, U, mul_add]
    _ = ENNReal.ofReal (a ^ p.val) * ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val) := by
          simp [A, ENNReal.ofReal_rpow_of_nonneg ha0 p.pos.le]

/-- Variational capacity is monotone under compact-set inclusion. -/
theorem variationalCapacity_mono {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K L : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ PParabolic.GeneralReference.continuation D b)
    (hLU : L ⊆ PParabolic.GeneralReference.continuation D b)
    (hKL : K ⊆ L) :
    PParabolic.GeneralReference.variationalCapacity p hp D b K hK hKU ≤
      PParabolic.GeneralReference.variationalCapacity p hp D b L hL hLU := by
  unfold PParabolic.GeneralReference.variationalCapacity
  change (⨅ φ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        ∀ z ∈ PParabolic.GeneralReference.continuation D b,
          K.indicator (fun _ => (1 : ℝ)) z ≤ f z},
      ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val)) ≤ _
  apply le_iInf
  intro ψ
  let χ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        ∀ z ∈ PParabolic.GeneralReference.continuation D b,
          K.indicator (fun _ => (1 : ℝ)) z ≤ f z} :=
    ⟨ψ.val, ψ.property.1, ψ.property.2.1, ψ.property.2.2.1, by
      intro z hz
      have hψ := ψ.property.2.2.2 z hz
      by_cases hzK : z ∈ K
      · have hzL : z ∈ L := hKL hzK
        have hψ' : 1 ≤ ψ.val z := by
          simpa [Set.indicator_of_mem hzL] using hψ
        simpa [Set.indicator_of_mem hzK] using hψ'
      · have hψ' : 0 ≤ ψ.val z := by
          by_cases hzL : z ∈ L
          · have h := ψ.property.2.2.2 z hz
            rw [Set.indicator_of_mem hzL] at h
            exact le_trans (by norm_num) h
          · have h := ψ.property.2.2.2 z hz
            simpa [Set.indicator_of_notMem hzL] using h
        simpa [Set.indicator_of_notMem hzK] using hψ'⟩
  exact iInf_le_of_le χ le_rfl

-- The literal variational-capacity infimum has nested dependent subtypes;
-- this helper needs a modest local elaboration budget above the default.

set_option maxHeartbeats 350000 in
/-- Variational capacity is continuous from above along an antitone sequence
of compact sets inside a fixed compact subset of the continuation. -/
theorem iInf_variationalCapacity_of_antitone {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSU : S ⊆ PParabolic.GeneralReference.continuation D b)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ))
    (hKj : ∀ j, IsCompact (Kj j)) (hdec : Antitone Kj)
    (hKjS : ∀ j, Kj j ⊆ S)
    (hKjU : ∀ j, Kj j ⊆ PParabolic.GeneralReference.continuation D b) :
    let K := ⋂ j, Kj j
    (⨅ j, PParabolic.GeneralReference.variationalCapacity p hp D b (Kj j)
      (hKj j) (hKjU j)) =
      PParabolic.GeneralReference.variationalCapacity p hp D b K
        (by
          have hclosed : IsClosed (⋂ j, Kj j) := isClosed_iInter fun j => (hKj j).isClosed
          exact hS.of_isClosed_subset hclosed (by
            intro z hz
            exact hKjS 0 (Set.mem_iInter.mp hz 0)))
        (by
          intro z hz
          exact hSU (hKjS 0 (Set.mem_iInter.mp hz 0))) := by
  classical
  dsimp
  let K := ⋂ j, Kj j
  have hclosed : IsClosed K := isClosed_iInter fun j => (hKj j).isClosed
  have hKcompact : IsCompact K := hS.of_isClosed_subset hclosed (by
    intro z hz
    exact hKjS 0 (Set.mem_iInter.mp hz 0))
  have hKU : K ⊆ PParabolic.GeneralReference.continuation D b := by
    intro z hz
    exact hSU (hKjS 0 (Set.mem_iInter.mp hz 0))
  let cap : ℕ → ℝ≥0∞ := fun j =>
    PParabolic.GeneralReference.variationalCapacity p hp D b (Kj j) (hKj j) (hKjU j)
  have hcapanti : Antitone cap := by
    intro i j hij
    apply variationalCapacity_mono p hp D b (Kj j) (Kj i)
      (hKj j) (hKj i) (hKjU j) (hKjU i)
    exact hdec hij
  apply le_antisymm
  · change (⨅ j, cap j) ≤
      PParabolic.GeneralReference.variationalCapacity p hp D b K hKcompact hKU
    unfold PParabolic.GeneralReference.variationalCapacity
    change (⨅ j, cap j) ≤
      ⨅ φ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        ∀ z ∈ PParabolic.GeneralReference.continuation D b,
          K.indicator (fun _ => (1 : ℝ)) z ≤ f z}, ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val)
    apply le_iInf
    intro φ
    let C := ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val)
    by_cases hCtop : C = ⊤
    · change (⨅ j, cap j) ≤ C
      simp [hCtop]
    · let a : ℕ → ℝ := fun m => 1 + 1 / ((m : ℝ) + 1)
      have ha : ∀ m, 1 < a m := by
        intro m
        dsimp [a]
        have hm : 0 < ((m : ℝ) + 1) := by positivity
        have hrecip : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      have hbound (m : ℕ) : (⨅ j, cap j) ≤
          ENNReal.ofReal (a m ^ p.val) * C := by
        let O := {z : PParabolic.Space n × ℝ | 1 < a m * φ.val z}
        have hO : IsOpen O := by
          apply isOpen_lt continuous_const
          exact continuous_const.mul φ.property.1.continuous
        have hKO : K ⊆ O := by
          intro z hz
          have hzU := hKU hz
          have hφ := φ.property.2.2.2 z hzU
          rw [Set.indicator_of_mem hz] at hφ
          dsimp [O]
          calc
            1 < a m := ha m
            _ ≤ a m * φ.val z := by nlinarith [le_of_lt (ha m), hφ]
        obtain ⟨N, hN⟩ := compact_sequence_eventually_subset_open
          Kj hKj hdec S hS hKjS O hO hKO
        have hKsubset : K ⊆ Kj N := Set.iInter_subset Kj N
        let ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        ∀ z ∈ PParabolic.GeneralReference.continuation D b,
          (Kj N).indicator (fun _ => (1 : ℝ)) z ≤ f z} :=
          ⟨a m • φ.val, (φ.property.1).const_smul (a m),
            φ.property.2.1.smul_left,
            (tsupport_smul_subset_right (fun _ => a m) φ.val).trans φ.property.2.2.1,
            by
              intro z hz
              have hφz := φ.property.2.2.2 z hz
              by_cases hzN : z ∈ Kj N
              · have hzO : z ∈ O := hN N le_rfl hzN
                rw [Set.indicator_of_mem hzN]
                dsimp [O] at hzO
                exact le_of_lt hzO
              · have hzK : z ∉ K := fun h => hzN (hKsubset h)
                rw [Set.indicator_of_notMem hzN]
                have hnonneg : 0 ≤ φ.val z := by
                  rw [Set.indicator_of_notMem hzK] at hφz
                  exact hφz
                exact mul_nonneg (by linarith [ha m]) hnonneg⟩
        have hcap : cap N ≤ ((∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a m • φ.val) z‖ ^ p.val) +
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        (a m • φ.val) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val) := by
          change PParabolic.GeneralReference.variationalCapacity p hp D b (Kj N)
              (hKj N) (hKjU N) ≤ _
          unfold PParabolic.GeneralReference.variationalCapacity
          exact iInf_le_of_le ψ le_rfl
        have hscale := variationalTestCost_const_smul_le p D b φ.val
          φ.property.1 φ.property.2.1 hp (a m) (le_of_lt (ha m))
        change (⨅ j, cap j) ≤ _
        exact (iInf_le cap N).trans (hcap.trans hscale)
      have hRhs_ne (m : ℕ) : ENNReal.ofReal (a m ^ p.val) * C ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCtop
      have hLne : (⨅ j, cap j) ≠ ⊤ :=
        ne_top_of_le_ne_top (hRhs_ne 0) (hbound 0)
      have hreal (m : ℕ) : (⨅ j, cap j).toReal ≤ a m ^ p.val * C.toReal := by
        have hmono := ENNReal.toReal_mono (hRhs_ne m) (hbound m)
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith [ha m]) _)] at hmono
        exact hmono
      have hrecip : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ha_lim : Tendsto a atTop (𝓝 1) := by
        have h :=
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hrecip
        simpa [a] using h
      have hp_lim : Tendsto (fun m : ℕ => a m ^ p.val) atTop (𝓝 1) := by
        have h := (Real.continuousAt_rpow_const 1 p.val (Or.inl one_ne_zero)).tendsto.comp ha_lim
        rw [Real.one_rpow] at h
        have heq : (fun m : ℕ => a m ^ p.val) = (fun x : ℝ => x ^ p.val) ∘ a := by
          funext m
          rfl
        rw [heq]
        exact h
      have hprod_lim : Tendsto (fun m : ℕ => a m ^ p.val * C.toReal) atTop
          (𝓝 C.toReal) := by
        simpa using hp_lim.mul_const C.toReal
      have htoReal : (⨅ j, cap j).toReal ≤ C.toReal :=
        ge_of_tendsto hprod_lim (Filter.Eventually.of_forall hreal)
      exact (ENNReal.toReal_le_toReal hLne hCtop).mp (by simpa [C] using htoReal)
  · apply le_iInf
    intro j
    change PParabolic.GeneralReference.variationalCapacity p hp D b K hKcompact hKU ≤ cap j
    apply variationalCapacity_mono p hp D b K (Kj j)
      hKcompact (hKj j) hKU (hKjU j)
    exact Set.iInter_subset _ j

end PParabolic.GeneralReference
end
