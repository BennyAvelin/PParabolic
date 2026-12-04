/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PhysicalEnergy
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.EnergyLimits
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PinnedValueLimits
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

private theorem c28RegRhsLimit (p : PParabolic.Exponent) (C B F V : ℝ)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    Tendsto (fun k => C * (B + ((δs k).val : ℝ) ^ p.val * V + F))
      atTop (𝓝 (C * (B + F))) := by
  have hd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_delta_energy_vanishes p δs hδs V
  have hB : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
  have h := ((hB.add hd).add_const F).const_mul C
  simpa only [add_zero] using h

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

private theorem c28ScalarTransport (s1 s2 g1 g2 B : ℝ)
    (hs : s1 = s2) (hg : g1 = g2) (h : s1 + g1 ≤ B) : s2 + g2 ≤ B := by
  subst s2 g2
  exact h

private theorem c28IfLeft {P : Prop} [Decidable P] (lhs C B F : ℝ)
    (hp : P) (h : lhs ≤ C * (B + F)) : lhs ≤ C * (if P then B + F else F) := by
  rw [if_pos hp]
  exact h

private theorem c28IfRight {P : Prop} [Decidable P] (lhs C B F : ℝ)
    (hp : ¬P) (h : lhs ≤ C * F) : lhs ≤ C * (if P then B + F else F) := by
  rw [if_neg hp]
  exact h

private theorem c28SmoothFromReg {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (C : ℝ)
    (hbound : ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) t‖ ^ (2 : ℕ)) +
        ‖(R.solution g data b δ).maps.G (R.solution g data b δ).lim.u‖ ^ p.val ≤
      C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
        (δ.val : ℝ) ^ p.val * (volume g.Q).toReal +
        g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
      else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) :
    let w := F.limit g data b.coefficient
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
      C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
        g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
      else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
  dsimp only
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos⟩
  by_cases hp : p.val ≤ 2
  · let δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
      Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p hp)
    have hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0) :=
      Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_exists_regularization_sequence p hp)
    have hconv := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_energy_convergence F R hId g data b hp δs hδs
    have hr := c28RegRhsLimit p C (‖b.coefficient‖ ^ p.val)
      (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) (volume g.Q).toReal δs hδs
    have hb : ∀ k,
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t‖ ^ (2 : ℕ)) +
          ‖(R.solution g data b (δs k)).maps.G (R.solution g data b (δs k)).lim.u‖ ^ p.val ≤
        C * (‖b.coefficient‖ ^ p.val + ((δs k).val : ℝ) ^ p.val * (volume g.Q).toReal +
          g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      intro k
      simpa only [if_pos hp] using hbound (δs k)
    have hn := c28ScalarEnergyPass
      (fun k => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k))‖ ^ (2 : ℕ))
      (fun k => ‖(R.solution g data b (δs k)).maps.G (R.solution g data b (δs k)).lim.u‖ ^ p.val)
      (fun k => C * (‖b.coefficient‖ ^ p.val +
        ((δs k).val : ℝ) ^ p.val * (volume g.Q).toReal +
        g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
      (‖(F.limit g data b.coefficient).U‖ ^ (2 : ℕ))
      (‖(F.limit g data b.coefficient).G (F.limit g data b.coefficient).u‖ ^ p.val)
      (C * (‖b.coefficient‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
      hconv.2.1 hconv.2.2 hr
      (fun k => c28EnergyToNorm _ _ _ (hb k))
    have hlimit := c28EnergyFromNorm (F.limit g data b.coefficient).U _ _ hn
    exact c28IfLeft _ C (‖b.coefficient‖ ^ p.val)
      (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) hp hlimit
  · have hp' : 2 < p.val := lt_of_not_ge hp
    let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp only [if_neg hp]⟩
    have heq := (hId.1 g data b).2 hp' δ
    have hb :
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) t‖ ^ (2 : ℕ)) +
          ‖(R.solution g data b δ).maps.G (R.solution g data b δ).lim.u‖ ^ p.val ≤
        C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      simpa only [if_neg hp] using hbound δ
    have hs := congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T =>
      ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U t‖ ^ (2 : ℕ)) heq.1
    have hg := congrArg (fun G : Lp (PParabolic.HilbertVec n) p.q g.μ => ‖G‖ ^ p.val) heq.2
    have hlimit := c28ScalarTransport _ _ _ _ _ hs hg hb
    exact c28IfRight _ C (‖b.coefficient‖ ^ p.val)
      (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) hp hlimit

/-- A positive constant bounds the energy of every regularized solution.
Assuming the limit family agrees with the regularized solutions on smooth
backgrounds and converges along every source-background approximation, it
also bounds the corresponding smooth-background limits. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_energy (p : PParabolic.Exponent) (n : ℕ) :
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
          else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) := by
  let C : ℝ := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_energy p)
  have hC := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_energy p)
  refine ⟨C, hC.1, ?_, ?_⟩
  · intro g data b δ z
    exact hC.2 g data b δ z
  · intro F R hId g data b
    exact Wiener.Resolutivity.Obstacle.c28SmoothFromReg F R hId g data b C
      (fun δ => hC.2 g data b δ (R.solution g data b δ))

end Wiener.Resolutivity.Obstacle
end
