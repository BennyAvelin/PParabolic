/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.UniformSpace.Dini
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
namespace Wiener
end Wiener

public section
open Filter Topology
namespace Wiener
 theorem _root_.PParabolic.FunctionSpaces.Internal.exists_uniformly_convergent_subsequence
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n))
    (heq : Equicontinuous f) (hb : ∃ M : ℝ, ∀ n x, |f n x| ≤ M) :
    ∃ (g : X → ℝ) (σ : ℕ → ℕ), Continuous g ∧ StrictMono σ ∧
      TendstoUniformly (fun n => f (σ n)) g atTop := by
  classical
  obtain ⟨M, hM⟩ := hb
  let F : ℕ → BoundedContinuousFunction X ℝ := fun n => BoundedContinuousFunction.mkOfCompact ⟨f n, hf n⟩
  have hcompact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc (Set.range F)
      (by rintro _ x ⟨n, rfl⟩; exact abs_le.mp (hM n x))
      (by
        have h : Equicontinuous (fun n x => F n x) := heq
        have h' := h.comp (fun a : Set.range F => a.property.choose)
        have he : ((fun n x => F n x) ∘ (fun a : Set.range F => a.property.choose)) =
            (fun a : Set.range F => (a.val : X → ℝ)) := by
          funext a
          exact congrArg (fun z : BoundedContinuousFunction X ℝ => (z : X → ℝ)) a.property.choose_spec
        rw [he] at h'
        exact h')
  obtain ⟨g, _, σ, hσ, hlim⟩ := hcompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨g, σ, g.continuous, hσ,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩
end Wiener

open Filter Topology
namespace Wiener
 theorem _root_.PParabolic.FunctionSpaces.Internal.tendstoUniformly_of_monotone_or_antitone
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) (hf : ∀ n, Continuous (f n))
    (hm : Monotone f ∨ Antitone f) (hg : Continuous g)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop := by
  rcases hm with hm | hm
  · exact Monotone.tendstoUniformly_of_forall_tendsto hf hm hg hlim
  · exact Antitone.tendstoUniformly_of_forall_tendsto hf hm hg hlim
end Wiener

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.source_exists_spaceTimeLp_isometry {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃ e : Lp E q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
        Lp (Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (e f t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t)) ∧
      (∀ g, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (g t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm g (x,t)) := by
  exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T q hq

theorem _root_.PParabolic.FunctionSpaces.Internal.source_exists_fullSobolev_joint_representatives {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD)
    (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
        StronglyMeasurable U ∧ StronglyMeasurable G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)) ∧
          (u t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) ∧
          PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i)) ∧
        ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ∞ →
          MemLp u q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
          MemLp (fun t => (u t).val.fst) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
          MemLp (fun t => (u t).val.snd) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
          (q = p.q → MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
            MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
            eLpNorm U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
              eLpNorm (fun t => (u t).val.fst) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
            eLpNorm G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
              eLpNorm (fun t => (u t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p hD b T u hu

theorem _root_.PParabolic.FunctionSpaces.Internal.source_bochner_fubini {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : Set (PParabolic.Space n)) (b T : ℝ) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun x => f (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    Integrable (fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∫ z, f z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      (∫ t, ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Integrable (fun t => f (x,t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    Integrable (fun x => ∫ t, f (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∫ z, f z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      (∫ x, ∫ t, f (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini D b T f hf

theorem _root_.PParabolic.FunctionSpaces.Internal.source_bochner_holder_dual_pairing {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (q r : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q r] (u : Lp X q μ) (ℓ : Lp (StrongDual ℝ X) r μ) :
    Integrable (fun t => ℓ t (u t)) μ ∧
      |∫ t, ℓ t (u t) ∂μ| ≤ ‖ℓ‖*‖u‖ := by
  exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing μ q r u ℓ

theorem _root_.PParabolic.FunctionSpaces.Internal.source_tendsto_dual_pairings {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (q r : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q r]
    (u : ℕ → Lp X q μ) (u₀ : Lp X q μ)
    (ℓ : ℕ → Lp (StrongDual ℝ X) r μ) (ℓ₀ : Lp (StrongDual ℝ X) r μ)
    (hconv : (Tendsto u atTop (𝓝 u₀) ∧
      ∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) r μ),
        Tendsto (fun k => L (ℓ k)) atTop (𝓝 (L ℓ₀))) ∨
      ((∀ L : StrongDual ℝ (Lp X q μ), Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) ∧
        Tendsto ℓ atTop (𝓝 ℓ₀))) :
    Tendsto (fun k => ∫ t, ℓ k t (u k t) ∂μ) atTop (𝓝 (∫ t, ℓ₀ t (u₀ t) ∂μ)) := by
  exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings μ q r u u₀ ℓ ℓ₀ hconv

end Wiener
