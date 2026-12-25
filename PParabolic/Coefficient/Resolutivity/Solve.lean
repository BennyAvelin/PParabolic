/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Resolutivity.Corrections
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Coefficient.Equation.ZeroExtension

/-! Interior corrections and their zero extension for coefficient resolutivity.

Each slab is solved by the mixed-slab evolution in `Equation/Evolution`, starting from zero and restarting from the previous
terminal value extended by zero.
Appendix A.3 proves the weak supersolution inequality on the reference cylinder, the weak equation inside the union of boxes, and comparison for nested unions. -/

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution

variable {n : ℕ}

namespace CorrectionPartition

variable {b c : ℝ} (O : CorrectionPartition b c n)

/-- Each slab cylinder lies in the union of boxes. -/
theorem slabCylinder_subset_carrier (i : Fin O.slabCount) :
    spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) ⊆ O.carrier := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [sectionAt, mem_iUnion] at hx
  obtain ⟨⟨j, hj1, hj2⟩, hxj⟩ := hx
  refine mem_iUnion.2 ⟨j, ?_⟩
  exact ⟨hxj, lt_of_le_of_lt hj1 ht.1, lt_of_lt_of_le ht.2 hj2⟩

end CorrectionPartition

/-- Zero extension of an `L²` section from one open set, restricted to another. -/
private def transferValue {D : Set (Space n)} (hD : MeasurableSet D) (D' : Set (Space n))
    (g : ValueLp D) : ValueLp D' :=
  (((memLp_indicator_iff_restrict hD.nullMeasurableSet).2 (Lp.memLp g)).restrict D').toLp _

private theorem transfer_value_ae {D : Set (Space n)} (hD : MeasurableSet D)
    (D' : Set (Space n)) (g : ValueLp D) :
    (transferValue hD D' g : Space n → ℝ) =ᵐ[spatialMeasure D']
      D.indicator (g : Space n → ℝ) :=
  MemLp.coeFn_toLp _

/-- Initial values of the successive slabs, chained through a slab solver `S`. -/
private def chainInit {p : Exponent} {b c : ℝ} (O : CorrectionPartition b c n)
    (S : (i : Fin O.slabCount) → ValueLp (O.sectionAt i) →
      CorrectionSlab p (O.isOpen_sectionAt i) (O.time i.castSucc) (O.time i.succ)) :
    (k : ℕ) → (hk : k < O.slabCount) → ValueLp (O.sectionAt ⟨k, hk⟩)
  | 0, _ => 0
  | k + 1, hk =>
    transferValue (O.isOpen_sectionAt ⟨k, by omega⟩).measurableSet _
      ((S ⟨k, by omega⟩ (chainInit O S k (by omega))).path
        (terminalTime (O.timeStrict (Fin.castSucc_lt_succ (i := ⟨k, by omega⟩)))))

private theorem isOpen_carrier {b c : ℝ} (O : CorrectionPartition b c n) : IsOpen O.carrier := by
  refine isOpen_iUnion fun j => ?_
  have : Analysis.Comparison.comparisonBox (O.lo j) (O.hi j) (O.bottom j) (O.top j) =
      Analysis.Comparison.spatialBox (O.lo j) (O.hi j) ×ˢ Ioo (O.bottom j) (O.top j) := by
    ext z; simp [Analysis.Comparison.comparisonBox, Analysis.Comparison.spatialBox]
  rw [this]
  exact (Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo

set_option linter.unusedVariables false in
/-- In dimension at least one, solve the structural shifted correction equation on successive slabs
of the box union fitted in the ball cylinder for an L^p shift and an essentially bounded
nonpositive source. The zero extension vanishes almost everywhere outside the union within the
ambient cylinder. -/
theorem exists_interior_correction {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T) (O : CorrectionPartition b (b + T) n) (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T))) (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0) : ∃ W : CorrectionSlabs p O, IsInteriorCorrection p A O a q W ∧ W.value =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ O.carrier)] 0 := by
  have hslab : ∀ (i : Fin O.slabCount) (g₀ : ValueLp (O.sectionAt i)),
      ∃ W : CorrectionSlab p (O.isOpen_sectionAt i) (O.time i.castSucc) (O.time i.succ),
        W.Solves A a q ∧
          W.path (initialTime (O.timeStrict (Fin.castSucc_lt_succ (i := i)))) = g₀ := by
    intro i g₀
    have hlt := O.timeStrict (Fin.castSucc_lt_succ (i := i))
    have hsub : spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) ⊆
        spaceTimeCylinder D₀ b (b + T) :=
      (O.slabCylinder_subset_carrier i).trans (subset_closure.trans hO)
    have hbdd : Bornology.IsBounded (O.sectionAt i) := by
      obtain ⟨r, -, hr⟩ := hD₀
      refine (Analysis.isBounded_euclideanBall (n := n) r).subset ?_
      intro x hx
      have hmem : (x, (O.time i.castSucc + O.time i.succ) / 2) ∈
          spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) :=
        ⟨hx, by constructor <;> linarith⟩
      have := (hsub hmem).1
      rwa [hr] at this
    have hμ : volume.restrict
        (spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)) ≤
        volume.restrict (spaceTimeCylinder D₀ b (b + T)) := Measure.restrict_mono hsub le_rfl
    exact ((exists_specialized_mixed_slab_evolution hn p ν Λ A (O.sectionAt i)
      (O.isOpen_sectionAt i) hbdd _ _ hlt).1 inferInstance).2.1 a q (ha.mono_measure hμ)
      (hq.mono_measure hμ) (ae_restrict_of_ae_restrict_of_subset hsub hq0) g₀
  choose S hS using hslab
  refine ⟨fun i => S i (chainInit O S i.val i.isLt), ⟨fun i => (hS _ _).1, ?_, ?_⟩, ?_⟩
  · rintro ⟨k, hk⟩ (rfl : k = 0)
    exact (hS _ _).2
  · rintro ⟨k, hk⟩ ⟨m, hm⟩ (rfl : k + 1 = m)
    rw [(hS _ _).2]
    exact transfer_value_ae _ _ _
  · refine ae_restrict_of_ae_restrict_of_subset (fun z hz => hz.2)
      ((ae_restrict_iff' (isOpen_carrier O).measurableSet.compl).2
        (Filter.Eventually.of_forall fun z hz => ?_))
    refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hzi => hz ?_) _
    exact O.slabCylinder_subset_carrier i hzi

set_option linter.unusedVariables false in
/-- The weak zero extension and nested order in `eq:resol-coefficient-extension` (forthcoming
revision of arXiv:2610.26466). -/
theorem interior_correction_zero_extension {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0) :
    (∀ (O : CorrectionPartition b (b + T) n)
      (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T))) (W : CorrectionSlabs p O),
      IsInteriorCorrection p A O a q W →
        PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A a)
          (spaceTimeCylinder D₀ b (b + T)) W.value W.gradient q ∧
        PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a)
          O.carrier W.value W.gradient q) ∧
    ∀ (O₁ O₂ : CorrectionPartition b (b + T) n), O₁.carrier ⊆ O₂.carrier →
      closure O₁.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)) →
      closure O₂.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)) →
      ∀ (W₁ : CorrectionSlabs p O₁) (W₂ : CorrectionSlabs p O₂),
        IsInteriorCorrection p A O₁ a q W₁ → IsInteriorCorrection p A O₂ a q W₂ →
        W₂.value ≤ᵐ[(volume.restrict (spaceTimeCylinder D₀ b (b + T)))] W₁.value := by
  have hA := (inferInstance : IsResolutivityStructure p ν Λ A)
  have hlocal : IsLocalResolutivityStructure p ν Λ (spaceTimeCylinder D₀ b (b + T)) A := by
    refine ⟨hA.ν_pos, hA.Λ_pos, fun ξ => (hA.measurable ξ).aemeasurable,
      ae_restrict_of_ae hA.continuous, ae_restrict_of_ae hA.coercive,
      ae_restrict_of_ae hA.growth, ae_restrict_of_ae hA.strictMono, ae_restrict_of_ae hA.odd, ?_⟩
    intro ε hε
    obtain ⟨C, hC⟩ := hA.uniformContinuous ε hε
    exact ⟨C, ae_restrict_of_ae hC⟩
  constructor
  · intro O hO W hW
    exact (coefficient_correction_zero_extension hn p ν Λ D₀ b T hD₀ hT A hlocal
      O hO a ha q hq hq0 W hW).1
  · intro O₁ O₂ hsub hO₁ hO₂ W₁ W₂ hW₁ hW₂
    exact (coefficient_correction_zero_extension hn p ν Λ D₀ b T hD₀ hT A hlocal
      O₁ hO₁ a ha q hq hq0 W₁ hW₁).2 O₁ hO₁ O₂ hO₂ hsub W₁ hW₁ W₂ hW₂

set_option linter.unusedVariables false in
/-- For an essentially bounded measurable source S on the cylinder, take h = 1 + ‖S‖∞ and q = -S -
h. The new source is essentially bounded, is almost everywhere at most minus one, and cancels S
+ h. -/
theorem bounded_correction_sources {n : ℕ} (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (S : Space n × ℝ → ℝ)
    (hS : MemLp S ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) :
    let h := 1 + lpNorm S ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T)));
    let q : Space n × ℝ → ℝ := fun z => -S z - h;
    MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ -1) ∧
      ∀ z, S z + h + q z = 0 := by
  dsimp only
  refine ⟨hS.neg.sub (memLp_top_const _), ?_, ?_⟩
  · filter_upwards [ae_le_lpNorm_exponent_top hS] with z hz
    rw [Real.norm_eq_abs] at hz
    linarith only [(neg_le_abs (S z)).trans hz]
  · intro z
    ring

end PParabolic.Coefficient.Internal
