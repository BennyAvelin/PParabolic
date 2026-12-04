/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes

import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.Perron.Perron.LowerPoissonModification
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Dirichlet.Comparison.PastingTheorem

/-! Contact-lowering gluing for balayage continuity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

/-- The lower Poisson replacement retains a local lower constant, and its compactly
supported lowering pastes to a superparabolic extension. -/
theorem contact_local_lowering_extension {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Ω O : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (lo hi : PParabolic.Space n) (s t c : ℝ)
    (hlohi : ∀ i, lo i < hi i) (hst : s < t) (htc : t < c)
    (hCO : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s c) ⊆ O)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hU : PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)))
    (hUbounded : ∃ M : ℝ, ∀ z ∈ Ω, |U z| ≤ M)
    (m : ℝ) (hmU : ∀ z ∈ O, m ≤ U z) :
    ∃ P : PParabolic.Space n × ℝ → ℝ,
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsSuperparabolic p O (fun z => (P z : EReal)) ∧
      (∃ M : ℝ, ∀ z ∈ O, |P z| ≤ M) ∧
      (∀ z ∈ O, m ≤ P z ∧ P z ≤ U z) ∧
      (∀ z ∈ O,
        z ∉ (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc s t) →
          P z = U z) ∧
      PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) P ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (W z : EReal)) ∧
      (∀ z ∈ O, W z = P z) ∧
      (∀ z ∉ O, W z = U z) ∧
      (∀ z,
        z ∉ (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc s t) →
          W z = U z) ∧
      (∀ z ∈ Ω, W z ≤ U z) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.comparisonBox lo hi s t
  let A : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc s t
  have hQsubC : Q ⊆ PParabolic.Analysis.Comparison.comparisonBox lo hi s c := by
    intro z hz
    rcases z with ⟨x, τ⟩
    rcases hz with ⟨hx, hsτ, hτt⟩
    exact ⟨hx, hsτ, lt_trans hτt htc⟩
  have hQO : closure Q ⊆ O := (closure_mono hQsubC).trans hCO
  have hUO : PParabolic.IsSuperparabolic p O (fun z => (U z : EReal)) :=
    ((PParabolic.IsSuperparabolic.translate_restrict
      hn p (Or.inr hp)).2.2.1 Ω O (fun z => (U z : EReal)) hU hO hOΩ)
  obtain ⟨M₀, hM₀⟩ := hUbounded
  have hUboundedO : ∃ M : ℝ, ∀ z ∈ O, |U z| ≤ M :=
    ⟨M₀, fun z hz => hM₀ z (hOΩ hz)⟩
  have hLower :=
    PParabolic.Perron.Internal.Resolutivity.Perron.lower_poisson_modification
      (le_trans (show 1 ≤ 2 by decide) hn) p O hO lo hi hlohi s t hst hQO
  rcases hLower with ⟨lower, hLower, _hMonotone, _hBoundary, _hTrace⟩
  let UO : {u : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p O (fun z => (u z : EReal)) ∧
      (∃ M : ℝ, ∀ z ∈ O, |u z| ≤ M)} :=
    ⟨U, hUO, hUboundedO⟩
  let P : PParabolic.Space n × ℝ → ℝ := lower UO
  rcases hLower UO with ⟨hP, hPbounded, hPbelow, hPagree, hPpara⟩
  have hPbounded' : ∃ M : ℝ, ∀ z ∈ O, |P z| ≤ M := by
    rcases hPbounded with ⟨M, hM⟩
    exact ⟨M, fun z hz => by simpa only [P, UO] using hM z hz⟩
  have hPbelow' : ∀ z ∈ O, P z ≤ U z := by
    intro z hz
    simpa only [P, UO] using hPbelow z hz
  have hPagree' : ∀ z ∈ O, z ∉ A → P z = U z := by
    intro z hz hzA
    simpa only [P, UO] using hPagree z hz hzA
  have hsc : s < c := hst.trans htc
  have hAtoC : A ⊆ PParabolic.Analysis.Comparison.comparisonBox lo hi s c := by
    rintro ⟨x, τ⟩ ⟨hx, hsτ, hτt⟩
    exact ⟨hx, hsτ, lt_of_le_of_lt hτt htc⟩
  have hAO : closure A ⊆ O := (closure_mono hAtoC).trans hCO
  have hBoundaryOutside :
      ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s c,
        z ∉ A := by
    rintro ⟨x, τ⟩ (⟨hx, hτ⟩ | ⟨hx, hτ⟩) hA
    · have hτs : τ = s := hτ
      exact (ne_of_gt hA.2.1) hτs
    · have hxNot : x ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := by
        rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq] at hx
        exact hx.2
      exact hxNot hA.1
  have hBoundaryO :
      PParabolic.Analysis.Comparison.comparisonBoundary lo hi s c ⊆ O := by
    intro z hz
    apply hCO
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsc]
    rcases hz with ⟨hx, hτ⟩ | ⟨hx, hτ⟩
    · have hτs : z.2 = s := hτ
      exact ⟨hx, by rw [hτs]; exact ⟨le_rfl, hsc.le⟩⟩
    · exact ⟨frontier_subset_closure hx, hτ⟩
  have hPconstantComparison := hP.2.2.2 lo hi s c hlohi hsc hCO
      (fun _ => m) continuousOn_const
      (PParabolic.Equation.Internal.Comparison.constant_parabolic p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s c) m)
      (by
        intro z hz
        change (m : EReal) ≤ (P z : EReal)
        rw [hPagree' z (hBoundaryO hz) (hBoundaryOutside z hz)]
        exact EReal.coe_le_coe_iff.mpr (hmU z (hBoundaryO hz)))
  have hPlower : ∀ z ∈ O, m ≤ P z := by
    intro z hz
    by_cases hzA : z ∈ A
    · have hzC : z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s c :=
        hAtoC hzA
      exact EReal.coe_le_coe_iff.mp (hPconstantComparison z hzC)
    · rw [hPagree' z hz hzA]
      exact hmU z hz
  have hPupper : ∀ z ∈ O, P z ≤ U z := hPbelow'
  let W : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ O then P z else U z
  let V : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum O
      (fun z => (U z : EReal)) (fun z => (P z : EReal))
  have hVin (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      V z = (P z : EReal) := by
    simp only [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hz]
    exact min_eq_right (EReal.coe_le_coe_iff.mpr (hPupper z hz))
  have hVout (z : PParabolic.Space n × ℝ) (hz : z ∉ closure A) :
      V z = (U z : EReal) := by
    by_cases hzO : z ∈ O
    · rw [hVin z hzO, hPagree' z hzO (fun hzA => hz (subset_closure hzA))]
    · simp only [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hzO]
  have hVlsc : LowerSemicontinuousOn V Ω := by
    intro z hz r hr
    by_cases hzO : z ∈ O
    · have hrP : r < (P z : EReal) := (hVin z hzO) ▸ hr
      have hevent : ∀ᶠ y in 𝓝 z, r < (P y : EReal) := by
        simpa only [hO.nhdsWithin_eq hzO] using hP.1 z hzO r hrP
      filter_upwards [hevent.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)] with y hyr hyO
      rwa [hVin y hyO]
    · have hzA : z ∉ closure A := fun hzA => hzO (hAO hzA)
      have hrU : r < (U z : EReal) := (hVout z hzA) ▸ hr
      filter_upwards [hU.1 z hz r hrU,
        mem_nhdsWithin_of_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hzA)] with y hyr hyA
      rwa [hVout y hyA]
  have hWsuper :=
    PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_superparabolic_source
      hn p (Or.inr hp) Ω O hΩ hO hOΩ
      (fun z => (U z : EReal)) (fun z => (P z : EReal)) hU hP hVlsc
  have hVeq : V = fun z => ((if z ∈ O then P z else U z : ℝ) : EReal) := by
    funext z
    by_cases hz : z ∈ O
    · simpa only [if_pos hz] using hVin z hz
    · simp only [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hz]
  change PParabolic.IsSuperparabolic p Ω V at hWsuper
  rw [hVeq] at hWsuper
  have hWon : ∀ z ∈ O, W z = P z := by
    intro z hzO
    simp only [W, if_pos hzO]
  have hWoff : ∀ z ∉ O, W z = U z := by
    intro z hzO
    simp only [W, if_neg hzO]
  have hWagree : ∀ z, z ∉ A → W z = U z := by
    intro z hzA
    by_cases hzO : z ∈ O
    · simp only [W, if_pos hzO]
      exact hPagree' z hzO hzA
    · simp only [W, if_neg hzO]
  have hWle : ∀ z ∈ Ω, W z ≤ U z := by
    intro z hzΩ
    by_cases hzO : z ∈ O
    · simp only [W, if_pos hzO]
      exact hPupper z hzO
    · simp only [W, if_neg hzO]
      exact le_rfl
  refine ⟨P, W, hP, hPbounded, ?_⟩
  refine ⟨?_, hPagree', hPpara, ?_, hWon, hWoff, hWagree, hWle⟩
  · intro z hz
    exact ⟨hPlower z hz, hPupper z hz⟩
  · simpa only [W] using hWsuper

end PParabolic.Internal.TierC.BalayageContinuousOn
