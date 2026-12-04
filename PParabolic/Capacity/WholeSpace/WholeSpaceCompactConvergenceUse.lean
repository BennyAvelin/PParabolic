/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.Comparison Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem srwf_continuous_le_of_ae_open {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f Q) (hg : ContinuousOn g Q)
    (hfg : ∀ᵐ z ∂volume.restrict Q, f z ≤ g z) :
    ∀ z ∈ Q, f z ≤ g z := by
  have hmaxC : ContinuousOn (fun z => max (f z - g z) 0) Q :=
    continuous_max.continuousOn.comp ((hf.sub hg).prodMk continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hmaxAE : (fun z => max (f z - g z) 0) =ᵐ[volume.restrict Q] fun _ => 0 := by
    filter_upwards [hfg] with z hz
    rw [max_eq_right (sub_nonpos.mpr hz)]
  intro z hz
  have hzero := Measure.eqOn_open_of_ae_eq hmaxAE hQ hmaxC continuousOn_const
  have h := le_max_left (f z - g z) 0
  have hzeroAt : max (f z - g z) 0 = 0 := @hzero z hz
  rw [hzeroAt] at h
  exact sub_nonpos.mp h

private theorem continuation_obstacle_sequence_E8_hypotheses {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψcompact : ∀ j, HasCompactSupport (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ M)
    (hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z) :
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, ContinuousOn (U j)
        (closure (PParabolic.euclideanBall R) ×ˢ Ici b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        0 ≤ U j z ∧ ψ j z ≤ U j z) ∧
      (∀ j, PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (fun z => (U j z : EReal))) ∧
      (∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j),
        ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, (U j z : EReal) ≤ v z) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j) z = (U j z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j)) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
        0 ≤ U j z ∧ U j z ≤ M) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
        Tendsto (fun j => U j z) atTop
          (𝓝 (sInf (Set.range fun j => U j z)))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hResult (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
        PParabolic.IsWeakSupersolution p Ω V ∧
        (∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ M ∧ ψ j z ≤ V z) ∧
        PParabolic.IsSuperparabolic p Ω (fun z => (V z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (V z : EReal) ≤ v z) ∧
        (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) z = (V z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V z : EReal)) := by
    obtain ⟨V, hcont, hweak, hrange, _hbottom, _hlateral, _htrace,
        _hcontact, _hoffsource, hsuper, hmin, hred, _hstrip, _hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b M hR hM
        (ψ j) (hψcont j) (hψcompact j) (hψsupport j) (hψbounds j)
    exact ⟨V, hcont, hweak, hrange, hsuper, hmin, hred⟩
  choose U hUcont hUweak hUrange hUsuper hUmin hUred using hResult
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U (j + 1) z ≤ U j z := by
    apply EReal.coe_le_coe_iff.mp
    have hmajor : (fun y => (U j y : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ (j + 1)) := by
      refine ⟨hUsuper j, ?_⟩
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr (hUrange j y hy).1, ?_⟩
      apply EReal.coe_le_coe_iff.mpr
      exact (hψanti j y).trans (hUrange j y hy).2.2
    exact hUmin (j + 1) _ hmajor z hz
  have hUantitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hUmono j z hz
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => U j z)
  have hSeqBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      BddBelow (Set.range fun j => U j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hUrange j z hz).1
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (hUantitone z hz) (hSeqBdd z hz)
  have hUboundAE (j : ℕ) :
      ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ M := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hUrange j z hz).1, (hUrange j z hz).2.1⟩
  have hWlimitAE :
      ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hPointLimit z hz
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  have hUraw (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  refine ⟨U, G, hUcont, (fun j z hz => ⟨(hUrange j z hz).1,
    (hUrange j z hz).2.2⟩), hUsuper, hUmin, ?_, hUraw, hUboundAE, hWlimitAE⟩
  intro j z hz
  exact hUred j z hz

/-- For the decreasing outer-obstacle sequence on the continuation cylinder,
the balayages and Riesz measures converge to those of the compact potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_compact_convergence_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L a b t₁ t₂ τ₁ τ₂ T : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (hbτ₁ : b < τ₁) (hτ₁t₁ : τ₁ < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ht₂τ₂ : t₂ < τ₂) (hτ₂T : τ₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 2 < L)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSbox : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j)) (hψsupport : ∀ j, tsupport (ψ j) ⊆ S)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψnearK : ∀ j, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψ j z = a)
    (hψanti : ∀ j z, ψ (j+1) z ≤ ψ j z)
    (hψevent : ∀ V, IsOpen V → K ⊆ V → ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
    let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
    K ⊆ Ω ∧ S ⊆ Ω ∧
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j z, z ∈ Ω → PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (ψ j) z = (U j z : EReal) ∧
        PParabolic.balayage p.val L b (ψ j) z = (U j z : EReal)) ∧
      (∀ j, ContinuousOn (U j) (closure (PParabolic.euclideanBall L) ×ˢ Ici b)) ∧
      (∀ j z, z ∈ Ω → 0 ≤ U j z ∧ U j z ≤ a ∧ ψ j z ≤ U j z) ∧
      (∀ z ∈ Ω, Antitone (fun j => U j z) ∧
        Tendsto (fun j => U j z) atTop (𝓝 (sInf (Set.range fun j => U j z)))) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ᵐ z ∂volume.restrict Ω,
        Tendsto (fun j => U j z) atTop (𝓝 (sInf (Set.range fun j => U j z)))) ∧
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω) (ν : ℕ → Measure Ω),
        PParabolic.IsWeakSupersolutionWith p.val Ω (fun z => sInf (Set.range fun j => U j z)) H ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => sInf (Set.range fun j => U j z)) H φ) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => φ.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => sInf (Set.range fun j => U j z)) H φ z ∂volume.restrict Ω) =
            ∫ z : Ω, φ.val z.val ∂μ) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) φ) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) φ z ∂volume.restrict Ω) =
            ∫ z : Ω, φ.val z.val ∂ν j) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = PParabolic.balayage p.val L b ψK z) ∧
        ∃ (uSource : PParabolic.Space n × ℝ → ℝ) (μSource : Measure Ω),
          PParabolic.IsWeakSupersolutionWith p.val Ω uSource H ∧
          (∀ᵐ z ∂volume.restrict Ω, (uSource z : EReal) = PParabolic.balayage p.val L b ψK z) ∧
          IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val uSource H φ) (volume.restrict Ω) ∧
            Integrable (fun z : Ω => φ.val z.val) μSource ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val uSource H φ z ∂volume.restrict Ω) =
              ∫ z : Ω, φ.val z.val ∂μSource) ∧
          PParabolic.IsWeakSupersolutionWith p.val Ω
            (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ)
              (volume.restrict Ω) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ z
              ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μSource) ∧ μ = μSource := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder L b
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  have hbt : b < T := hbτ₁.trans (hτ₁t₁.trans (lt_of_le_of_lt ht₁t₂ (ht₂τ₂.trans hτ₂T)))
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b T ha hbt.le
  have hRL : R+1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hKΩ : K ⊆ Ω := by
    intro z hz
    obtain ⟨hx,ht⟩ := hKbox hz
    exact ⟨lt_trans (lt_trans hx (by linarith : R < R+1)) hRL,
      hbτ₁.trans (hτ₁t₁.trans_le ht.1)⟩
  have hSΩ : S ⊆ Ω := by
    intro z hz
    obtain ⟨hx,ht⟩ := hSbox hz
    exact ⟨lt_trans hx hRL,hbτ₁.trans ht.1⟩
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω := (hψsupport j).trans hSΩ
  have hψK (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : a ≤ ψ j z := by
    obtain ⟨V,_hV,hKV,hVψ⟩ := hψnearK j
    exact le_of_eq (hVψ z (hKV hz)).symm
  have hψtail : ∀ ε > 0, ∃ N, ∀ j, N ≤ j → ∀ z ∈ Ω, ψ j z ≤ a+ε := by
    intro ε hε
    refine ⟨0,?_⟩
    intro j _ z _
    exact (hψbounds j z).2.trans (le_add_of_nonneg_right hε.le)
  have hψKb (z : PParabolic.Space n × ℝ) : 0 ≤ ψK z ∧ ψK z ≤ a := by
    by_cases hz : z ∈ K <;> simp [ψK,hz,ha]
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
  obtain ⟨U,G,hUcont,hUrange,hUsuper,hUmin,hred,hraw,hbounds,hlim⟩ :=
    Wiener.Necessity.continuation_obstacle_sequence_E8_hypotheses hn p.val hpRange L b a hLpos ha ψ hψcont hψcompact hψΩ hψbounds hψanti
  have hUupper (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U j z ≤ a := by
    apply Wiener.Necessity.srwf_continuous_le_of_ae_open Ω hΩopen (U j) (fun _ => a)
      ((hUcont j).mono (fun z hy => by
        change z.1 ∈ PParabolic.euclideanBall L ∧ b < z.2 at hy
        exact ⟨subset_closure hy.1,le_of_lt hy.2⟩)) continuousOn_const
      ((hbounds j).mono (fun _ hy => hy.2)) z hz
  have hUanti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    apply EReal.coe_le_coe_iff.mp
    have hmajor : (fun y => (U j y : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val Ω (ψ (j+1)) := by
      refine ⟨hUsuper j,?_⟩
      intro y hy
      exact ⟨by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (hUrange j y hy).1,
        EReal.coe_le_coe_iff.mpr ((hψanti j y).trans (hUrange j y hy).2)⟩
    exact hUmin (j+1) _ hmajor z hz
  have hUpointlim (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => U j z) atTop (𝓝 (sInf (Set.range fun j => U j z))) := by
    have hbdd : BddBelow (Set.range fun j => U j z) :=
      ⟨0,by rintro y ⟨j,rfl⟩; exact (hUrange j z hz).1⟩
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (hUanti z hz) hbdd
  obtain ⟨H,hH,_hLimitData,μ,ν,hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,_hMass⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p.val Ω hΩopen a U G
      (fun z => sInf (Set.range fun j => U j z)) hraw hbounds hlim
  obtain ⟨uSource,μSource,hSource,hSourceAE,hLimitAE,hμSloc,hμSreg,hμSrep,hμeq⟩ :=
    PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification hn p.val hpRange Ω hΩopen a ha K hKΩ ψ
      hψK hψevent hψtail U U (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
      hUrange hUsuper hUmin H hH μ hμloc hμreg hμrep
  have hreg := PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source p.val Ω hΩopen a ha ψK (fun z _ => hψKb z)
  have hSourcePin : ∀ᵐ z ∂volume.restrict Ω, (uSource z : EReal) = PParabolic.balayage p.val L b ψK z := by
    filter_upwards [hSourceAE,ae_restrict_mem hΩopen.measurableSet] with z hz hzΩ
    exact hz.trans (hreg z hzΩ)
  have hLimitPin : ∀ᵐ z ∂volume.restrict Ω,
      ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = PParabolic.balayage p.val L b ψK z := by
    filter_upwards [hLimitAE,ae_restrict_mem hΩopen.measurableSet] with z hz hzΩ
    exact hz.trans (hreg z hzΩ)
  have hSourceReal : uSource =ᵐ[volume.restrict Ω]
      (fun z => (PParabolic.balayage p.val L b ψK z).toReal) := by
    filter_upwards [hSourcePin] with z hz
    have hh := congrArg EReal.toReal hz
    simpa only [EReal.toReal_coe] using hh
  have hSourceRaw := PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source hSourceReal hSource
  have hSourceCanonicalRep (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ)
          (volume.restrict Ω) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μSource := by
    have hInt : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val uSource H φ =ᵐ[volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ := by
      filter_upwards [hSourceReal] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
    exact ⟨(hμSrep φ).1.congr hInt,(integral_congr_ae hInt).symm.trans (hμSrep φ).2.2⟩
  refine ⟨hKΩ,hSΩ,U,G,?_,hUcont,?_,?_,hraw,hbounds,hlim,H,μ,ν,hH,hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,hLimitPin,uSource,μSource,hSource,hSourcePin,hμSloc,hμSreg,hμSrep,hSourceRaw,hSourceCanonicalRep,hμeq⟩
  · intro j z hz
    exact hred j z hz
  · intro j z hz
    exact ⟨(hUrange j z hz).1,hUupper j z hz,(hUrange j z hz).2⟩
  · intro z hz
    exact ⟨hUanti z hz,hUpointlim z hz⟩
end Wiener.Necessity
