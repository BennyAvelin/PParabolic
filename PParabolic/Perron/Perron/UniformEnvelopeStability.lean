/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.EnvelopeDatumMonotonicity
import PParabolic.Perron.Perron.EnvelopeTranslation
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

namespace Wiener.PotentialTheory

open Filter Set Wiener Wiener.Comparison
open scoped Topology

private abbrev rn198FiniteOn {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (f : C(frontier Θ, ℝ)) : Prop :=
  ∀ z ∈ Θ,
    PParabolic.upperPerronEnvelope p Θ f z ≠ ⊥ ∧
    PParabolic.upperPerronEnvelope p Θ f z ≠ ⊤ ∧
    PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊥ ∧
    PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊤

private theorem rn198_real_abs_bound (a b : EReal) (d : ℝ)
    (haBot : a ≠ ⊥) (haTop : a ≠ ⊤)
    (hbBot : b ≠ ⊥) (hbTop : b ≠ ⊤)
    (hab : a ≤ b + (d : EReal)) (hba : b ≤ a + (d : EReal)) :
    |a.toReal - b.toReal| ≤ d := by
  have ha : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal haTop haBot
  have hb : ((b.toReal : ℝ) : EReal) = b := EReal.coe_toReal hbTop hbBot
  have habR : a.toReal ≤ b.toReal + d := by
    apply EReal.coe_le_coe_iff.mp
    calc
      (a.toReal : EReal) = a := ha
      _ ≤ b + (d : EReal) := hab
      _ = ((b.toReal + d : ℝ) : EReal) := by rw [EReal.coe_add, hb]
  have hbaR : b.toReal ≤ a.toReal + d := by
    apply EReal.coe_le_coe_iff.mp
    calc
      (b.toReal : EReal) = b := hb
      _ ≤ a + (d : EReal) := hba
      _ = ((a.toReal + d : ℝ) : EReal) := by rw [EReal.coe_add, ha]
  apply abs_le.mpr
  constructor <;> linarith

private theorem rn198_range_bdd_of_compactSpace {α : Type} [TopologicalSpace α]
    [CompactSpace α] (q : α → ℝ) (hq : Continuous q) :
    BddAbove (Set.range q) := by
  rw [← image_univ]
  exact (isCompact_univ.image hq).bddAbove

/-- Uniform stability of both literal Perron envelopes in every dimension,
using the full-range comparison and order and finiteness estimates. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_uniform_stability_full_range_source {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty)
    (hΘopen : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (f g : C(frontier Θ, ℝ)) :
    (∀ z ∈ Θ,
      PParabolic.upperPerronEnvelope p Θ f z ≠ ⊥ ∧ PParabolic.upperPerronEnvelope p Θ f z ≠ ⊤ ∧
      PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊥ ∧ PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊤) ∧
    (∀ z ∈ Θ,
      PParabolic.upperPerronEnvelope p Θ g z ≠ ⊥ ∧ PParabolic.upperPerronEnvelope p Θ g z ≠ ⊤ ∧
      PParabolic.lowerPerronEnvelope p Θ g z ≠ ⊥ ∧ PParabolic.lowerPerronEnvelope p Θ g z ≠ ⊤) ∧
    sSup (Set.range fun z : Θ =>
      |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
        (PParabolic.upperPerronEnvelope p Θ g z).toReal|) ≤
      sSup (Set.range fun ζ : frontier Θ => |f ζ - g ζ|) ∧
    sSup (Set.range fun z : Θ =>
      |(PParabolic.lowerPerronEnvelope p Θ f z).toReal -
        (PParabolic.lowerPerronEnvelope p Θ g z).toReal|) ≤
      sSup (Set.range fun ζ : frontier Θ => |f ζ - g ζ|) := by
  classical
  rcases hΘne with ⟨zΘ, hzΘ⟩
  let zΘ' : Θ := ⟨zΘ, hzΘ⟩
  have hΘne' : Θ.Nonempty := ⟨zΘ, hzΘ⟩
  obtain ⟨_mf, _Mf, _hminF, _hmF, hmaxF, _hMF, _hUClassF, _hLClassF,
      hBoundsF⟩ := PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source hn p Θ hΘne' hΘopen hΘbdd f
  obtain ⟨_mg, _Mg, _hminG, _hmG, _hmaxG, _hMG, _hUClassG, _hLClassG,
      hBoundsG⟩ := PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source hn p Θ hΘne' hΘopen hΘbdd g
  rcases hmaxF with ⟨ζmaxF, _⟩
  have hFrontierNonempty : Nonempty (frontier Θ) := ⟨ζmaxF⟩
  have hFrontierCompact : IsCompact (frontier Θ) :=
    hΘbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have instRN198FrontierCompact : CompactSpace (frontier Θ) :=
    (isCompact_iff_compactSpace).mp hFrontierCompact
  let q : frontier Θ → ℝ := fun ζ => |f ζ - g ζ|
  have hq : Continuous q := by
    change Continuous (fun ζ : frontier Θ => |f ζ - g ζ|)
    fun_prop
  have hRangeBdd : BddAbove (Set.range q) :=
    @Wiener.PotentialTheory.rn198_range_bdd_of_compactSpace (frontier Θ) inferInstance
      instRN198FrontierCompact q hq
  let d : ℝ := sSup (Set.range q)
  have hBoundaryDifference : ∀ ζ : frontier Θ, q ζ ≤ d := by
    intro ζ
    exact le_csSup hRangeBdd ⟨ζ, rfl⟩
  let gPlus : C(frontier Θ, ℝ) := g + ContinuousMap.const (frontier Θ) d
  let fPlus : C(frontier Θ, ℝ) := f + ContinuousMap.const (frontier Θ) d
  have hfgPlus : ∀ ζ, f ζ ≤ gPlus ζ := by
    intro ζ
    change f ζ ≤ g ζ + d
    have h := (abs_le.mp (hBoundaryDifference ζ)).2
    linarith
  have hgfPlus : ∀ ζ, g ζ ≤ fPlus ζ := by
    intro ζ
    change g ζ ≤ f ζ + d
    have h := (abs_le.mp (hBoundaryDifference ζ)).1
    linarith
  have hMonoFG := PParabolic.Perron.Internal.PotentialTheory.perron_literal_monotonicity p Θ f gPlus hfgPlus
  have hMonoGF := PParabolic.Perron.Internal.PotentialTheory.perron_literal_monotonicity p Θ g fPlus hgfPlus
  have hShiftG := PParabolic.Perron.Internal.PotentialTheory.perron_literal_add_constant p Θ g d
  have hShiftF := PParabolic.Perron.Internal.PotentialTheory.perron_literal_add_constant p Θ f d
  have hUpperFG : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.upperPerronEnvelope p Θ f z ≤
        PParabolic.upperPerronEnvelope p Θ gPlus z := by
    intro z
    simpa only [PParabolic.upperPerronEnvelope, PParabolic.upperPerronClass] using
      (hMonoFG z).1
  have hUpperGF : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.upperPerronEnvelope p Θ g z ≤
        PParabolic.upperPerronEnvelope p Θ fPlus z := by
    intro z
    simpa only [PParabolic.upperPerronEnvelope, PParabolic.upperPerronClass] using
      (hMonoGF z).1
  have hLowerFG : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.lowerPerronEnvelope p Θ f z ≤
        PParabolic.lowerPerronEnvelope p Θ gPlus z := by
    intro z
    simpa only [PParabolic.lowerPerronEnvelope, PParabolic.lowerPerronClass] using
      (hMonoFG z).2
  have hLowerGF : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.lowerPerronEnvelope p Θ g z ≤
        PParabolic.lowerPerronEnvelope p Θ fPlus z := by
    intro z
    simpa only [PParabolic.lowerPerronEnvelope, PParabolic.lowerPerronClass] using
      (hMonoGF z).2
  have hUpperShiftG : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.upperPerronEnvelope p Θ gPlus z =
        PParabolic.upperPerronEnvelope p Θ g z + (d : EReal) := by
    intro z
    simpa only [gPlus, PParabolic.upperPerronEnvelope, PParabolic.upperPerronClass,
      ContinuousMap.add_apply, ContinuousMap.const_apply] using (hShiftG z).1
  have hUpperShiftF : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.upperPerronEnvelope p Θ fPlus z =
        PParabolic.upperPerronEnvelope p Θ f z + (d : EReal) := by
    intro z
    simpa only [fPlus, PParabolic.upperPerronEnvelope, PParabolic.upperPerronClass,
      ContinuousMap.add_apply, ContinuousMap.const_apply] using (hShiftF z).1
  have hLowerShiftG : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.lowerPerronEnvelope p Θ gPlus z =
        PParabolic.lowerPerronEnvelope p Θ g z + (d : EReal) := by
    intro z
    simpa only [gPlus, PParabolic.lowerPerronEnvelope, PParabolic.lowerPerronClass,
      ContinuousMap.add_apply, ContinuousMap.const_apply] using (hShiftG z).2
  have hLowerShiftF : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.lowerPerronEnvelope p Θ fPlus z =
        PParabolic.lowerPerronEnvelope p Θ f z + (d : EReal) := by
    intro z
    simpa only [fPlus, PParabolic.lowerPerronEnvelope, PParabolic.lowerPerronClass,
      ContinuousMap.add_apply, ContinuousMap.const_apply] using (hShiftF z).2
  have hFiniteF : Wiener.PotentialTheory.rn198FiniteOn p Θ f := by
    intro z hz
    rcases hBoundsF z hz with ⟨_, _, _, hLB, hLT, hUB, hUT⟩
    exact ⟨hUB, hUT, hLB, hLT⟩
  have hFiniteG : Wiener.PotentialTheory.rn198FiniteOn p Θ g := by
    intro z hz
    rcases hBoundsG z hz with ⟨_, _, _, hLB, hLT, hUB, hUT⟩
    exact ⟨hUB, hUT, hLB, hLT⟩
  have hUpperPointwise : ∀ z : Θ,
      |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
        (PParabolic.upperPerronEnvelope p Θ g z).toReal| ≤ d := by
    intro z
    rcases hFiniteF z.val z.property with ⟨hfBot, hfTop, _, _⟩
    rcases hFiniteG z.val z.property with ⟨hgBot, hgTop, _, _⟩
    apply Wiener.PotentialTheory.rn198_real_abs_bound _ _ d hfBot hfTop hgBot hgTop
    · exact (hUpperFG z.val).trans (by rw [hUpperShiftG])
    · exact (hUpperGF z.val).trans (by rw [hUpperShiftF])
  have hLowerPointwise : ∀ z : Θ,
      |(PParabolic.lowerPerronEnvelope p Θ f z).toReal -
        (PParabolic.lowerPerronEnvelope p Θ g z).toReal| ≤ d := by
    intro z
    rcases hFiniteF z.val z.property with ⟨_, _, hfBot, hfTop⟩
    rcases hFiniteG z.val z.property with ⟨_, _, hgBot, hgTop⟩
    apply Wiener.PotentialTheory.rn198_real_abs_bound _ _ d hfBot hfTop hgBot hgTop
    · exact (hLowerFG z.val).trans (by rw [hLowerShiftG])
    · exact (hLowerGF z.val).trans (by rw [hLowerShiftF])
  have hUpperSup :
      sSup (Set.range fun z : Θ =>
        |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
          (PParabolic.upperPerronEnvelope p Θ g z).toReal|) ≤ d := by
    apply csSup_le (show (Set.range fun z : Θ =>
      |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
        (PParabolic.upperPerronEnvelope p Θ g z).toReal|).Nonempty from
      ⟨|(PParabolic.upperPerronEnvelope p Θ f zΘ').toReal -
        (PParabolic.upperPerronEnvelope p Θ g zΘ').toReal|, ⟨zΘ', rfl⟩⟩)
    rintro y ⟨z, rfl⟩
    exact hUpperPointwise z
  have hLowerSup :
      sSup (Set.range fun z : Θ =>
        |(PParabolic.lowerPerronEnvelope p Θ f z).toReal -
          (PParabolic.lowerPerronEnvelope p Θ g z).toReal|) ≤ d := by
    apply csSup_le (show (Set.range fun z : Θ =>
      |(PParabolic.lowerPerronEnvelope p Θ f z).toReal -
        (PParabolic.lowerPerronEnvelope p Θ g z).toReal|).Nonempty from
      ⟨|(PParabolic.lowerPerronEnvelope p Θ f zΘ').toReal -
        (PParabolic.lowerPerronEnvelope p Θ g zΘ').toReal|, ⟨zΘ', rfl⟩⟩)
    rintro y ⟨z, rfl⟩
    exact hLowerPointwise z
  refine ⟨hFiniteF, hFiniteG, ?_, ?_⟩
  · simpa only [d, q] using hUpperSup
  · simpa only [d, q] using hLowerSup


end Wiener.PotentialTheory
