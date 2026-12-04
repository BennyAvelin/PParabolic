/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Hot.BoundedEnergyHarnack

/-! Initial-time weak Harnack estimate with the original joint normalization constants. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

/-- Initial-time weak Harnack estimate with the original joint normalization constants. -/
theorem PParabolic.weakHarnack_degenerate_initial (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ u0 : PParabolic.Space n → ℝ,
      (∀ r : ℝ, 0 < r → r < 8*R →
          MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u0 x) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T0)) (𝓝 0)) →
      let t := t0
      let f := u0
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ))))) :=
  @PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_initial n hn p hp
