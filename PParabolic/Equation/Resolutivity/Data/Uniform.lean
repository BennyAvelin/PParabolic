/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Each whole-space resolvent slice has a unique continuous representative.
The theorem gives a uniform limit for positive parameters. -/
module
public import PParabolic.Equation.Resolutivity.Data.Lipschitz
public import PParabolic.Equation.Resolutivity.Data.Euler
import PParabolic.Equation.Resolutivity.Data.BallMass
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Data

open MeasureTheory Set
open scoped ENNReal Topology

/-- The unique continuous representatives of the source resolvent slices
converge uniformly to the original datum as the regularization parameter tends
through all positive values to zero. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_uniform_convergence
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {T Lx Lt : ℝ}
    (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (z : ∀ _t : Icc (0 : ℝ) T,
      PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))))
    (hvalue : ∀ t, (z t).val.fst =ᵐ[volume] fun x => G (x, t))
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y))
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|)
    (B : ℝ)
    (hB : B = sSup (Set.range fun t : Icc (0 : ℝ) T =>
      ∫ x, ‖(z t).val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n))))
    (hBdd : BddAbove (Set.range fun t : Icc (0 : ℝ) T =>
      ∫ x, ‖(z t).val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n)))) :
    ∃ F : {lam : ℝ // 0 < lam} → PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
      (∀ lam, Continuous (F lam)) ∧
      (∀ lam t, (fun x => F lam (x, t)) =ᵐ[volume]
        fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn (lam : ℝ) lam.property
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
      (∀ (lam : {lam : ℝ // 0 < lam}) H, Continuous H →
        (∀ t, (fun x => H (x, t)) =ᵐ[volume]
          fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn (lam : ℝ) lam.property
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) →
        H = F lam) ∧
      (∀ lam x y t s,
        |F lam (x, t) - F lam (y, s)| ≤
          Lx * PParabolic.spatialLength (x - y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
      (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
        ∀ lam : ℝ, (hlam : 0 < lam) → lam < δ →
          ∀ x t, |F ⟨lam, hlam⟩ (x, t) - G (x, t)| < ε) := by
  classical
  have hW1p : ∀ t : Icc (0 : ℝ) T,
      ∃ w : PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))),
        (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => G (x, t) := by
    intro t
    exact ⟨z t, hvalue t⟩
  have hFamily : ∀ lam : {lam : ℝ // 0 < lam},
      ∃ f : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
        Continuous f ∧
        (∀ t, (fun x => f (x, t)) =ᵐ[volume]
          fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn (lam : ℝ) lam.property
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
        (∀ H, Continuous H →
          (∀ t, (fun x => H (x, t)) =ᵐ[volume]
            fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn (lam : ℝ) lam.property
              (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) →
          H = f) ∧
        (∀ x y t s,
          |f (x, t) - f (y, s)| ≤
            Lx * PParabolic.spatialLength (x - y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
        (∀ x t, |f (x, t)| ≤
          sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |G q|)) ∧
        sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |f q|) ≤
          sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |G q|) := by
    intro lam
    exact PParabolic.Equation.Internal.Resolutivity.Data.exists_unique_jointly_continuous_resolvent_source
      hn p hT G hG hSupport hW1p hsp htime lam.val lam.property
  let F : {lam : ℝ // 0 < lam} → PParabolic.Space n × Icc (0 : ℝ) T → ℝ :=
    fun lam => Classical.choose (hFamily lam)
  have hFspec (lam : {lam : ℝ // 0 < lam}) :
      Continuous (F lam) ∧
      (∀ t, (fun x => F lam (x, t)) =ᵐ[volume]
        fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn (lam : ℝ) lam.property
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
      (∀ H, Continuous H →
        (∀ t, (fun x => H (x, t)) =ᵐ[volume]
          fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn (lam : ℝ) lam.property
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) →
        H = F lam) ∧
      (∀ x y t s,
        |F lam (x, t) - F lam (y, s)| ≤
          Lx * PParabolic.spatialLength (x - y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
      (∀ x t, |F lam (x, t)| ≤
        sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |G q|)) ∧
      sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |F lam q|) ≤
        sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |G q|) := by
    exact Classical.choose_spec (hFamily lam)
  have hBallLimit := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_uniform_limit_of_ball_mass
    hn p hT G hG hSupport z hvalue hsp htime B hB hBdd
  rcases hBallLimit with ⟨_, _, _, huniform⟩
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam
    exact (hFspec lam).1
  · intro lam t
    exact (hFspec lam).2.1 t
  · intro lam H hH hAE
    exact (hFspec lam).2.2.1 H hH hAE
  · intro lam x y t s
    exact (hFspec lam).2.2.2.1 x y t s
  · intro ε hε
    rcases huniform ε hε with ⟨δ, hδ, hsmall⟩
    refine ⟨δ, hδ, ?_⟩
    intro lam hlam hlt x t
    let l : {lam : ℝ // 0 < lam} := ⟨lam, hlam⟩
    obtain ⟨f, hf, _hunique⟩ := hsmall lam hlam hlt
    have hsame : f = F l := by
      exact (hFspec l).2.2.1 f hf.1 hf.2.1
    have herr := hf.2.2.2 x t
    rw [hsame] at herr
    simpa [l] using herr

end Wiener.Resolutivity.Data
