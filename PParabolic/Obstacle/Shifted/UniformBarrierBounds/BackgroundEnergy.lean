/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.SmoothEnergy
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.EnergyLimits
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

private theorem c28EnergyToNorm {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [NormedAddCommGroup E]
    (U : C(K, E)) (G B : ℝ)
    (h : (⨆ t : K, ‖U t‖ ^ (2 : ℕ)) + G ≤ B) : ‖U‖ ^ (2 : ℕ) + G ≤ B := by
  rw [← PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_sup_sq_eq_norm_sq U]
  exact h

private theorem c28EnergyFromNorm {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [NormedAddCommGroup E]
    (U : C(K, E)) (G B : ℝ)
    (h : ‖U‖ ^ (2 : ℕ) + G ≤ B) : (⨆ t : K, ‖U t‖ ^ (2 : ℕ)) + G ≤ B := by
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_sup_sq_eq_norm_sq U]
  exact h

private theorem c28ScalarEnergyPass (Ss Gs rhs : ℕ → ℝ) (S G B : ℝ)
    (hS : Tendsto Ss atTop (𝓝 S)) (hG : Tendsto Gs atTop (𝓝 G))
    (hR : Tendsto rhs atTop (𝓝 B)) (h : ∀ k, Ss k + Gs k ≤ rhs k) : S + G ≤ B := by
  exact le_of_tendsto_of_tendsto (hS.add hG) hR (Eventually.of_forall h)

private theorem c28IfLeft {P : Prop} [Decidable P] (lhs C B F : ℝ)
    (hp : P) (h : lhs ≤ C * (B + F)) : lhs ≤ C * (if P then B + F else F) := by
  rw [if_pos hp]
  exact h

private theorem c28IfRight {P : Prop} [Decidable P] (lhs C B F : ℝ)
    (hp : ¬P) (h : lhs ≤ C * F) : lhs ≤ C * (if P then B + F else F) := by
  rw [if_neg hp]
  exact h

private theorem c28BackgroundFromSmooth {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (C : ℝ)
    (hbound : ∀ b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g,
      let w := F.limit g data b.coefficient
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
        C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
          g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
        else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) :
    let w := F.limit g data a
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
      C * (if p.val ≤ 2 then ‖a‖ ^ p.val +
        g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
      else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
  dsimp only
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos⟩
  have hconv := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_energy_convergence F R hId g data a seq
  by_cases hp : p.val ≤ 2
  · have hr := (hconv.2.2.2.add_const
      (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)).const_mul C
    have hb : ∀ k,
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t‖ ^ (2 : ℕ)) +
          ‖(F.limit g data (seq.fields k).coefficient).G
            (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val ≤
        C * (‖(seq.fields k).coefficient‖ ^ p.val +
          g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      intro k
      simpa only [if_pos hp] using hbound (seq.fields k)
    have hn := c28ScalarEnergyPass
      (fun k => ‖(F.limit g data (seq.fields k).coefficient).U‖ ^ (2 : ℕ))
      (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
        (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val)
      (fun k => C * (‖(seq.fields k).coefficient‖ ^ p.val +
        g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
      (‖(F.limit g data a).U‖ ^ (2 : ℕ))
      (‖(F.limit g data a).G (F.limit g data a).u‖ ^ p.val)
      (C * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
      hconv.2.1 hconv.2.2.1 hr
      (fun k => c28EnergyToNorm _ _ _ (hb k))
    have hlimit := c28EnergyFromNorm (F.limit g data a).U _ _ hn
    exact c28IfLeft _ C (‖a‖ ^ p.val)
      (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) hp hlimit
  · have hr : Tendsto (fun _ : ℕ =>
        C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) atTop
        (𝓝 (C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))) :=
      tendsto_const_nhds
    have hb : ∀ k,
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t‖ ^ (2 : ℕ)) +
          ‖(F.limit g data (seq.fields k).coefficient).G
            (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val ≤
        C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      intro k
      simpa only [if_neg hp] using hbound (seq.fields k)
    have hn := c28ScalarEnergyPass
      (fun k => ‖(F.limit g data (seq.fields k).coefficient).U‖ ^ (2 : ℕ))
      (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
        (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val)
      (fun _ : ℕ => C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
      (‖(F.limit g data a).U‖ ^ (2 : ℕ))
      (‖(F.limit g data a).G (F.limit g data a).u‖ ^ p.val)
      (C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
      hconv.2.1 hconv.2.2.1 hr
      (fun k => c28EnergyToNorm _ _ _ (hb k))
    have hlimit := c28EnergyFromNorm (F.limit g data a).U _ _ hn
    exact c28IfRight _ C (‖a‖ ^ p.val)
      (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) hp hlimit

private theorem c28EnergySplit (p C B F lhs : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : lhs ≤ C * (if p ≤ 2 then B + F else F)) :
    lhs ≤ C * (B + F) ∧ (2 < p → lhs ≤ C * F) := by
  by_cases hp : p ≤ 2
  · refine ⟨?_, ?_⟩
    · simpa only [if_pos hp] using h
    · intro hp'
      exact False.elim ((not_le_of_gt hp') hp)
  · have hb : lhs ≤ C * F := by simpa only [if_neg hp] using h
    refine ⟨hb.trans ?_, fun _ => hb⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hC

/-- A positive constant bounds the energy of every regularized solution.
Assuming the limit family agrees with the regularized solutions on smooth
backgrounds and converges along every source-background approximation, it
also bounds the corresponding smooth-background and source-coefficient
limits, with a background-independent bound for `p > 2`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_energy (p : PParabolic.Exponent) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
        (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)),
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ z t‖ ^ (2 : ℕ)) +
          ‖z.maps.G z.lim.u‖ ^ p.val ≤
        C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
          (δ.val : ℝ) ^ p.val * (volume g.Q).toReal +
          g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
        else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        let w := F.limit g data b.coefficient
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
            g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
          else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
        ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          C * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
        (2 < p.val → (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) +
          ‖w.G w.u‖ ^ p.val ≤
          C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))) := by
  let C : ℝ := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_energy p n)
  have hC := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_energy p n)
  refine ⟨C, hC.1, hC.2.1, hC.2.2, ?_⟩
  intro F R hId g data a
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a := Classical.choice (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_source_approximation g a)
  have h := Wiener.Resolutivity.Obstacle.c28BackgroundFromSmooth F R hId g data a seq C
    (fun b => hC.2.2 F R hId g data b)
  dsimp only
  exact Wiener.Resolutivity.Obstacle.c28EnergySplit p.val C (‖a‖ ^ p.val)
    (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) _ hC.1.le
    (Real.rpow_nonneg (norm_nonneg a) p.val) h

end Wiener.Resolutivity.Obstacle
end
