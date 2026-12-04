/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ExtendWeakLimit
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TLQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TLDualQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩

/-- The graph weak limits determine one real-time representative and every weak
trace of the same given path family, including the zero initial trace. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_abstract_source_limits
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (hJ : DenseRange J) (p : PParabolic.Exponent) {T : ℝ} (hT : 0 < T)
    (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (f : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (us : ℕ → Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (fs : ℕ → Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H)) (B : ℝ)
    (U : ℕ → ℝ → H) (source : ℝ → H)
    (hbound : ∀ j t, ‖A j t‖ ≤ B)
    (hA : ∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (us j t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hformula : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (v : V),
      inner ℝ (A j t) (J v) =
        ∫ τ, fs j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)
    (hseq : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), U j t.val = A j t)
    (huweak : ∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)),
      Tendsto (fun j => L (us j)) atTop (𝓝 (L u)))
    (hfweak : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)),
      Tendsto (fun j => L (fs j)) atTop (𝓝 (L f)))
    (hderiv : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (J (u t)) (J v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hsource : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => source t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => J (u t))) :
    ∃ ULimit : ℝ → H,
      ContinuousOn ULimit (Set.Icc 0 T) ∧ ULimit 0 = 0 ∧
      ULimit =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] source ∧
      (∀ t, 0 ≤ t → t ≤ T → ∀ L : StrongDual ℝ H,
        Tendsto (fun j => L (U j t)) atTop (𝓝 (L (ULimit t)))) := by
  have hRothe := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_abstract_trace_limits J hJ p hT u f us fs A B
    hbound hA hformula huweak hfweak hderiv
  let C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H) := Classical.choose hRothe
  have hs := Classical.choose_spec hRothe
  have hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => source t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    hsource.trans hs.1
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_extend_weak_limit hT J hJ source A C B U (fun j => j)
    hbound hs.2.2.2.2.1 hseq hs.2.1 hrep

end Wiener.Resolutivity.Obstacle
end
