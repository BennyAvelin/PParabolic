/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Hot.BoundedEnergyHarnack
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Equation.Weak.TraceFilter

/-! The selected bounded weak Harnack frame and its two estimate projections. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

/-- The source cylinder used by the fixed, (manuscript, `full:thm:bounded-energy-harnack`). -/
abbrev boundedHarnackCylinder {n : ℕ} (x : PParabolic.Space n) (R b T : ℝ) :
    Set (PParabolic.Space n × ℝ) :=
  PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)

/-- The centered spatial ball used by the fixed bounded-frame hypotheses. -/
abbrev boundedHarnackBall {n : ℕ} (x : PParabolic.Space n) (r : ℝ) :
    Set (PParabolic.Space n) :=
  PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r

/-- The exact estimate shared by the two projections, (manuscript,
`full:thm:bounded-energy-harnack`). -/
abbrev bounded_harnack_estimate {n : ℕ} (p : PParabolic.Exponent) (C1 C2 : ℝ)
    (x : PParabolic.Space n) (R b T t : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (f : PParabolic.Space n → ℝ) : Prop :=
  let S := b + T - t
  let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x R)).toReal⁻¹ *
    ∫ y in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x R, f y
  M = 0 ∨ (0 < M ∧
    let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
    (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
      (C2 : EReal) * essInf (fun z => (u z : EReal))
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))

/-- The complete selected output of the source bounded-energy construction, (manuscript,
`full:lem:normalized-harnack-receiver`; `full:thm:bounded-energy-harnack`). -/
abbrev bounded_harnack_source (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) : Prop :=
  ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
    C1 = H * Mc ^ (p.val - 2) ∧ C2 = Mc / ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
    (∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        (PParabolic.IsWeakSupersolutionWith p
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo t0 (t0 + T0)) u G ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo t0 (t0 + T0)),
            0 ≤ u z) ∧
          MemLp u ∞ (volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo t0 (t0 + T0))) ∧
          PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
            (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R)) t0 (t0 + T0) u G ∧
          ∀ r : ℝ, 0 < r → r < 8 * R → ∀ τ ∈ Ioo t0 (t0 + T0),
            MemLp (fun x => u (x, τ)) 2
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun x => u (x, a) - u (x, τ)) 2
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
              (𝓝[Ioo t0 (t0 + T0)] τ) (𝓝 0)) →
        ∀ t ∈ Ioo t0 (t0 + T0),
          let f := fun x => u (x, t)
          let S := t0 + T0 - t
          let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
            ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
          0 ≤ M ∧
          (M = 0 ∨
            (0 < M ∧
              let K := M / Mc
              let L := K ^ (p.val - 2) * S / R ^ p.val
              let v := fun z : PParabolic.Space n × ℝ =>
                if z.2 = 0 then K⁻¹ * f (x0 + R • z.1)
                else K⁻¹ * u (x0 + R • z.1, t + K ^ (2 - p.val) * R ^ p.val * z.2)
              let F := fun z : PParabolic.Space n × ℝ =>
                (R / K) • G (x0 + R • z.1, t + K ^ (2 - p.val) * R ^ p.val * z.2)
              let Θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
              PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
              (∀ x : PParabolic.Space n, v (x, 0) = K⁻¹ * f (x0 + R • x)) ∧
              (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
                v z = K⁻¹ * u (x0 + R • z.1, t + K ^ (2 - p.val) * R ^ p.val * z.2)) ∧
              (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
                  (0 : PParabolic.Space n) 1)).toReal⁻¹ *
                (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall
                  (0 : PParabolic.Space n) 1, v (x, 0)) = Mc ∧
              0 < Θ ∧ Θ ≤ S ∧
              (H ≤ L →
                Θ = H * R ^ p.val * K ^ (2 - p.val) ∧
                (∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
                    (0 : PParabolic.Space n) 4 ×ˢ Ioo (H / 2) H), ϑ ≤ v z) ∧
                (M : EReal) ≤ (C2 : EReal) * essInf (fun z => (u z : EReal))
                  (volume.restrict
                    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4 * R) ×ˢ
                      Ioo (t + Θ / 2) (t + Θ)))) ∧
              (L < H → Θ = S ∧ M < (C1 * R ^ p.val / S) ^ (1 / (p.val - 2))) ∧
              (M : EReal) ≤ ((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) +
                (C2 : EReal) * essInf (fun z => (u z : EReal))
                  (volume.restrict
                    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4 * R) ×ˢ
                      Ioo (t + Θ / 2) (t + Θ)))))) ∧
    (∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        (PParabolic.IsWeakSupersolutionWith p
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo t0 (t0 + T0)) u G ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo t0 (t0 + T0)),
            0 ≤ u z) ∧
          MemLp u ∞ (volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo t0 (t0 + T0))) ∧
          PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
            (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R)) t0 (t0 + T0) u G ∧
          ∀ r : ℝ, 0 < r → r < 8 * R → ∀ τ ∈ Ioo t0 (t0 + T0),
            MemLp (fun x => u (x, τ)) 2
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun x => u (x, a) - u (x, τ)) 2
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
              (𝓝[Ioo t0 (t0 + T0)] τ) (𝓝 0)) →
        ∀ u0 : PParabolic.Space n → ℝ,
          (∀ r : ℝ, 0 < r → r < 8 * R →
            MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun x => u (x, a) - u0 x) 2
              (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0 + T0)) (𝓝 0)) →
          let t := t0
          let f := u0
          let S := t0 + T0 - t
          let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
            ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
          0 ≤ M ∧
          (M = 0 ∨
            (0 < M ∧
              let K := M / Mc
              let L := K ^ (p.val - 2) * S / R ^ p.val
              let v := fun z : PParabolic.Space n × ℝ =>
                if z.2 = 0 then K⁻¹ * f (x0 + R • z.1)
                else K⁻¹ * u (x0 + R • z.1, t + K ^ (2 - p.val) * R ^ p.val * z.2)
              let F := fun z : PParabolic.Space n × ℝ =>
                (R / K) • G (x0 + R • z.1, t + K ^ (2 - p.val) * R ^ p.val * z.2)
              let Θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
              PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
              (∀ x : PParabolic.Space n, v (x, 0) = K⁻¹ * f (x0 + R • x)) ∧
              (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
                v z = K⁻¹ * u (x0 + R • z.1, t + K ^ (2 - p.val) * R ^ p.val * z.2)) ∧
              (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
                  (0 : PParabolic.Space n) 1)).toReal⁻¹ *
                (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall
                  (0 : PParabolic.Space n) 1, v (x, 0)) = Mc ∧
              0 < Θ ∧ Θ ≤ S ∧
              (H ≤ L →
                Θ = H * R ^ p.val * K ^ (2 - p.val) ∧
                (∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
                    (0 : PParabolic.Space n) 4 ×ˢ Ioo (H / 2) H), ϑ ≤ v z) ∧
                (M : EReal) ≤ (C2 : EReal) * essInf (fun z => (u z : EReal))
                  (volume.restrict
                    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4 * R) ×ˢ
                      Ioo (t + Θ / 2) (t + Θ)))) ∧
              (L < H → Θ = S ∧ M < (C1 * R ^ p.val / S) ^ (1 / (p.val - 2))) ∧
              (M : EReal) ≤ ((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) +
                (C2 : EReal) * essInf (fun z => (u z : EReal))
                  (volume.restrict
                    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4 * R) ×ˢ
                      Ioo (t + Θ / 2) (t + Θ))))))

/-- One fixed source witness. Its named projections below select all constants and both estimates
from this same witness, (manuscript, `full:lem:normalized-harnack-receiver`;
`full:thm:bounded-energy-harnack`). -/
structure BoundedHarnackFrame (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) : Type where
  /-- The selected output used by every frame projection, (manuscript,
`full:lem:normalized-harnack-receiver`; `full:thm:bounded-energy-harnack`). -/
  selected : bounded_harnack_source n hn p hp

/-- The normalized mass parameter selected by, (manuscript, `full:lem:normalized-harnack-receiver`). -/
noncomputable abbrev BoundedHarnackFrame.Mc {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) : ℝ :=
  Classical.choose frame.selected

/-- The normalized horizon selected by, (manuscript, `full:lem:normalized-harnack-receiver`). -/
noncomputable abbrev BoundedHarnackFrame.H {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) : ℝ :=
  Classical.choose (Classical.choose_spec frame.selected)

/-- The normalized receiver level selected by, (manuscript, `full:lem:normalized-harnack-receiver`). -/
noncomputable abbrev BoundedHarnackFrame.ϑ {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec frame.selected))

/-- The common correction and waiting-time constant selected by, (manuscript,
`full:thm:bounded-energy-harnack`). -/
noncomputable abbrev BoundedHarnackFrame.C1 {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec frame.selected)))

/-- The common essential-infimum coefficient selected by, (manuscript,
`full:thm:bounded-energy-harnack`). -/
noncomputable abbrev BoundedHarnackFrame.C2 {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec frame.selected))))

/-- Positivity and the defining identities for every projection, (manuscript,
`full:lem:normalized-harnack-receiver`; `full:thm:bounded-energy-harnack`). -/
theorem BoundedHarnackFrame.constants_spec {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) :
    0 < frame.Mc ∧ 0 < frame.H ∧ 0 < frame.ϑ ∧
      frame.C1 = frame.H * frame.Mc ^ (p.val - 2) ∧
      frame.C2 = frame.Mc / frame.ϑ ∧ 0 < frame.C1 ∧ 0 < frame.C2 := by
  rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec frame.selected)))) with
    ⟨hMc, hH, hϑ, hC1, hC2, hC1pos, hC2pos, _, _⟩
  exact ⟨hMc, hH, hϑ, hC1, hC2, hC1pos, hC2pos⟩

/-- Interior estimate with its source-path and section-trace hypotheses, (manuscript,
`full:thm:bounded-energy-harnack`). -/
theorem BoundedHarnackFrame.interior {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) :
    ∀ (x : PParabolic.Space n) (R b T : ℝ), 0 < R → 0 < T →
    ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (boundedHarnackCylinder x R b T) u G →
      (∀ᵐ z ∂volume.restrict (boundedHarnackCylinder x R b T), 0 ≤ u z) →
      MemLp u ∞ (volume.restrict (boundedHarnackCylinder x R b T)) →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (boundedHarnackBall x (8 * R)) b (b + T) u G →
      (∀ r : ℝ, 0 < r → r < 8 * R → ∀ t ∈ Ioo b (b + T),
        MemLp (fun y => u (y, t)) 2 (volume.restrict (boundedHarnackBall x r)) ∧
        Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - u (y, t)) 2
          (volume.restrict (boundedHarnackBall x r))) (𝓝[Ioo b (b + T)] t) (𝓝 0)) →
      ∀ t ∈ Ioo b (b + T),
        bounded_harnack_estimate p frame.C1 frame.C2 x R b T t u (fun y => u (y, t)) := by
  classical
  let h1 := Classical.choose_spec frame.selected
  let h2 := Classical.choose_spec h1
  let h3 := Classical.choose_spec h2
  let h4 := Classical.choose_spec h3
  rcases Classical.choose_spec h4 with
    ⟨_, _, _, _, _, _, _, hInterior, _⟩
  intro x R b T hR hT u G hWeak hNonneg hBounded hPaths hTrace t ht
  have h := hInterior x R b T hR hT u G
    ⟨hWeak, hNonneg, hBounded, hPaths, hTrace⟩ t ht
  rcases h with ⟨_, hcase⟩
  rcases hcase with hzero | ⟨hpos, _, _, _, _, _, _, _, _, hEstimate⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hpos, hEstimate⟩

/-- Essential initial-trace estimate using the prescribed `initialTraceFilter`, (manuscript,
`full:thm:bounded-energy-harnack`). -/
theorem BoundedHarnackFrame.initial {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2 < p.val} (frame : BoundedHarnackFrame n hn p hp) :
    ∀ (x : PParabolic.Space n) (R b T : ℝ), 0 < R → 0 < T →
    ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (boundedHarnackCylinder x R b T) u G →
      (∀ᵐ z ∂volume.restrict (boundedHarnackCylinder x R b T), 0 ≤ u z) →
      MemLp u ∞ (volume.restrict (boundedHarnackCylinder x R b T)) →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (boundedHarnackBall x (8 * R)) b (b + T) u G →
      (∀ r : ℝ, 0 < r → r < 8 * R → ∀ t ∈ Ioo b (b + T),
        MemLp (fun y => u (y, t)) 2 (volume.restrict (boundedHarnackBall x r)) ∧
        Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - u (y, t)) 2
          (volume.restrict (boundedHarnackBall x r))) (𝓝[Ioo b (b + T)] t) (𝓝 0)) →
      ∀ f : PParabolic.Space n → ℝ,
        (∀ r : ℝ, 0 < r → r < 8 * R →
          MemLp f 2 (volume.restrict (boundedHarnackBall x r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - f y) 2
            (volume.restrict (boundedHarnackBall x r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b (b + T)) (𝓝 0)) →
        bounded_harnack_estimate p frame.C1 frame.C2 x R b T b u f := by
  classical
  let h1 := Classical.choose_spec frame.selected
  let h2 := Classical.choose_spec h1
  let h3 := Classical.choose_spec h2
  let h4 := Classical.choose_spec h3
  rcases Classical.choose_spec h4 with
    ⟨_, _, _, _, _, _, _, _, hInitial⟩
  intro x R b T hR hT u G hWeak hNonneg hBounded hPaths hSections f hTrace
  have h := hInitial x R b T hR hT u G
    ⟨hWeak, hNonneg, hBounded, hPaths, hSections⟩ f hTrace
  rcases h with ⟨_, hcase⟩
  rcases hcase with hzero | ⟨hpos, _, _, _, _, _, _, _, _, hEstimate⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hpos, hEstimate⟩

/-- (manuscript, `full:lem:normalized-harnack-receiver`; `full:thm:bounded-energy-harnack`): make
one call to the bounded-energy construction and retain that fixed witness for its common
constants and two estimate projections. -/
def boundedHarnackFrame (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) : BoundedHarnackFrame n hn p hp :=
  ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_construction
    n hn p hp⟩
end PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants
end
