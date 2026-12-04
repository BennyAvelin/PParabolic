/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Dirichlet.Comparison.Pasting
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.API.ExponentGuards
import PParabolic.Analysis.Topology.LowerSemicontinuousPasting
import PParabolic.Obstacle.Reduction.CollarMajorant
import PParabolic.Obstacle.Reduction.ClippedMajorant
import PParabolic.Dirichlet.Comparison.PastingTheorem

/-! A raw pointwise majorant obtained by pasting a clipped shift to a global collar. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped Topology

namespace PParabolic.Supersolutions.Comparison

/-- for each tolerance, the owner's fixed global collar yields one radius after which every finite
ball majorant can be pasted with its bounded real shift. The resulting function is a whole-space
raw majorant, agrees with the stated formulas on and off the ball continuation, and is bounded
by the shift inside. The same exterior collar neighborhood proves the lower semicontinuity seam. -/
theorem exists_pasted_pointwiseMajorant {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (H : PParabolic.Space n × ℝ → EReal) (Rδ : ℝ),
      PParabolic.IsSuperparabolic p Set.univ H ∧
      (∀ z, (0 : EReal) ≤ H z ∧ H z ≤ (a : EReal)) ∧
      (∀ y ∈ K, H y = (a : EReal)) ∧
      0 < Rδ ∧
      (∀ (R b : ℝ), Rδ ≤ R → b ≤ b₀ →
        ∀ z : PParabolic.Space n × ℝ,
          z ∉ (PParabolic.euclideanBall R ×ˢ Ioi b) →
            ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧ z ∈ U ∧
              ∀ y ∈ U, H y < (δ : EReal)) ∧
      (∀ (R b : ℝ), Rδ ≤ R → b ≤ b₀ →
        let G : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi b
        K ⊆ G →
        ∀ v : PParabolic.Space n × ℝ → EReal,
          v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p G
            (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) →
          let m : PParabolic.Space n × ℝ → EReal := fun z => min (v z) (a : EReal)
          let w : PParabolic.Space n × ℝ → EReal := fun z => (((m z).toReal + δ : ℝ) : EReal)
          let F : PParabolic.Space n × ℝ → EReal :=
            PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G H w
          (∀ z ∈ G, F z = min (H z) (w z)) ∧
          (∀ z ∉ G, F z = H z) ∧
          F ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Set.univ
            (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) ∧
          (∀ z ∈ G, F z ≤ w z)) := by
  obtain ⟨r₀, bStar, tStar, b₁, A, W, g, H,
      ⟨hencl, hb₁, hA, hW, hg, hHform, hHcont, hHsuper,
        hHbounds, hHK, hHbefore, hHW, hCollar⟩⟩ :=
    PParabolic.Supersolutions.Comparison.exists_collar_majorant_on_reference
      hn p hp hp₂ K hK a ha b₀ hb₀
  obtain ⟨Rδ, hRδ, hSmallNeighborhood⟩ := hCollar δ hδ
  classical
  have hpPasting :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases hp with hpSingular | hpDegenerate
    · exact Or.inl hpSingular
    · linarith
  refine ⟨H, Rδ, hHsuper, hHbounds, hHK, hRδ, hSmallNeighborhood, ?_⟩
  intro R b hR hb G hKG v hv
  let m : PParabolic.Space n × ℝ → EReal := fun z => min (v z) (a : EReal)
  let w : PParabolic.Space n × ℝ → EReal := fun z => (((m z).toReal + δ : ℝ) : EReal)
  let F : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G H w
  have hRpos : 0 < R := lt_of_lt_of_le hRδ hR
  have hGopen : IsOpen G := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨hmMajorant, hmProperties, hwSuper⟩ :=
    PParabolic.Supersolutions.Comparison.clipped_shifted_majorant
      p G hGopen K hK hKG a ha v hv δ hδ
  have hwLower (z : PParabolic.Space n × ℝ) (hz : z ∈ G) :
      (δ : EReal) ≤ w z := by
    change (δ : EReal) ≤ (((m z).toReal + δ : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr (hmProperties z hz).2.2.2
  have hseam : ∀ z ∈ (Set.univ : Set (PParabolic.Space n × ℝ)), z ∉ G →
      ∃ U : Set (PParabolic.Space n × ℝ), U ∈ 𝓝 z ∧
        ∀ y ∈ U ∩ Set.univ ∩ G, H y ≤ w y := by
    intro z _hzUniv hzG
    obtain ⟨U, hU, hzU, hsmall⟩ := hSmallNeighborhood R b hR hb z hzG
    refine ⟨U, hU.mem_nhds hzU, ?_⟩
    intro y hy
    have hyG : y ∈ G := hy.2
    exact (le_of_lt (hsmall y hy.1.1)).trans (hwLower y hyG)
  have hFlsc : LowerSemicontinuousOn F Set.univ := by
    dsimp only [F]
    exact PParabolic.Analysis.lowerSemicontinuousOn_paste_of_seam_le
      Set.univ G hGopen H w hHsuper.1 hwSuper.1 hseam
  have hFsuper : PParabolic.IsSuperparabolic p Set.univ F := by
    dsimp only [F]
    exact PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_superparabolic_source
      hn p hpPasting Set.univ G isOpen_univ hGopen (subset_univ G)
      H w hHsuper hwSuper hFlsc
  have hFnonneg (z : PParabolic.Space n × ℝ) : (0 : EReal) ≤ F z := by
    by_cases hzG : z ∈ G
    · have hδnonneg : (0 : EReal) ≤ (δ : EReal) :=
        EReal.coe_le_coe_iff.mpr hδ.le
      have hmin : (0 : EReal) ≤ min (H z) (w z) :=
        le_min (hHbounds z).1 (hδnonneg.trans (hwLower z hzG))
      simpa [F, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using hmin
    · simpa [F, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using
        (hHbounds z).1
  have hFmajorant : F ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      Set.univ (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) := by
    refine ⟨hFsuper, ?_⟩
    intro z _hzUniv
    refine ⟨hFnonneg z, ?_⟩
    by_cases hzK : z ∈ K
    · have hzG : z ∈ G := hKG hzK
      have hmLower : (a : EReal) ≤ m z := by
        simpa only [Set.indicator_of_mem hzK, mul_one] using
          (hmMajorant.2 z hzG).2
      have hmUpper : m z ≤ (a : EReal) := (hmProperties z hzG).2.1
      have hmEq : m z = (a : EReal) := le_antisymm hmUpper hmLower
      have hmReal : (m z).toReal = a := by
        have hcoe := congrArg EReal.toReal hmEq
        simpa using hcoe
      have hwAbove : (a : EReal) ≤ w z := by
        change (a : EReal) ≤ (((m z).toReal + δ : ℝ) : EReal)
        rw [hmReal]
        exact EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right hδ.le)
      have hFz : F z = (a : EReal) := by
        simpa [F, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
          hzG, hHK z hzK] using (min_eq_left hwAbove)
      have htarget : (a : EReal) ≤ F z := by
        rw [hFz]
      simpa only [Set.indicator_of_mem hzK, mul_one] using htarget
    · simpa only [Set.indicator_of_notMem hzK, mul_zero, EReal.coe_zero] using
        hFnonneg z
  refine ⟨?_, ?_, hFmajorant, ?_⟩
  · intro z hzG
    simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]
  · intro z hzG
    simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]
  · intro z hzG
    simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]

end PParabolic.Supersolutions.Comparison
