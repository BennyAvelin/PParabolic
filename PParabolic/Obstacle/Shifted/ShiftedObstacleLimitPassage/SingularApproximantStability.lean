/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalSingularStability
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalDiagonalLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceFluxClasses
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.VaryingRegularizedFlux
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceApprox
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private def c29SingularBody {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (K B C : ℝ) : Prop :=
  ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
      ∀ (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g), ‖a.coefficient‖ + ‖b.coefficient‖ ≤ B →
      ∀ (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      let za := R.solution g data a δ
      let zb := R.solution g data b δ
      let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
      let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
      let Ua : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
      let Ub : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
      let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
        PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y) - PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y)
      ‖Ua - Ub‖ ^ (2 : ℕ) +
        (eLpNorm (fun y => ga y - gb y) p.q g.μ).toReal ^ (2 : ℕ) ≤
        C * (eLpNorm E p.dual.q g.μ).toReal ^ (2 : ℕ)

private theorem c29_singular_constant {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ c29SingularBody p g K B C := by
  unfold c29SingularBody
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_uniform_physical_singular_stability p hp g K B hK hB

attribute [local irreducible] c29SingularBody

private theorem c29_apply_singular_body {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B C : ℝ) (hAll : c29SingularBody p g K B C)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (hq : ‖data.q‖ ≤ K)
    (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (hB : ‖a.coefficient‖ + ‖b.coefficient‖ ≤ B)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) :
    let za := R.solution g data a δ
    let zb := R.solution g data b δ
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    let Ua : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
    let Ub : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
    ‖Ua-Ub‖ ^ (2 : ℕ) + (eLpNorm (fun y => ga y-gb y) p.q g.μ).toReal ^ (2 : ℕ) ≤
      C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y) -
        PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y)) p.dual.q g.μ).toReal ^ (2 : ℕ) := by
  unfold c29SingularBody at hAll
  exact hAll data hq a b hB δ R

private theorem c29_singular_limit_at {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B C : ℝ) (hAll : c29SingularBody p g K B C)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (hq : ‖data.q‖ ≤ K)
    (a b : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0))
    (hB : ∀ᶠ k in atTop, ‖(aseq.fields k).coefficient‖ + ‖(bseq.fields k).coefficient‖ ≤ B)
    (hUA : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U))
    (hUB : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k)
      (R.solution g data (bseq.fields k) (δs k))) atTop (𝓝 (F.limit g data b).U))
    (hGA : Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
      (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)))
    (hGB : Tendsto (fun k => (R.solution g data (bseq.fields k) (δs k)).maps.G
      (R.solution g data (bseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data b).G (F.limit g data b).u))) :
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
      ‖(F.limit g data a).G (F.limit g data a).u -
        (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ) := by
  let d0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields 0) (δs 0)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure g.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d0).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure g.μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
    infer_instance
  let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k))
  let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) (R.solution g data (bseq.fields k) (δs k))
  let ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
    (R.solution g data (aseq.fields k) (δs k)).maps.G
      (R.solution g data (aseq.fields k) (δs k)).lim.u
  let gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
    (R.solution g data (bseq.fields k) (δs k)).maps.G
      (R.solution g data (bseq.fields k) (δs k)).lim.u
  let FA : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (gb k)).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb k y))
  let FB : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (bseq.fields k) (δs k)) (gb k)).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb k y))
  have hFA (k : ℕ) : FA k =ᵐ[g.μ] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p (δs k).val (fun x => (aseq.fields k).coefficient x) y (gb k y) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_regularized_flux_class p hp g data (aseq.fields k) (δs k) (gb k)).2.1
  have hFB (k : ℕ) : FB k =ᵐ[g.μ] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p (δs k).val (fun x => (bseq.fields k).coefficient x) y (gb k y) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_regularized_flux_class p hp g data (bseq.fields k) (δs k) (gb k)).2.1
  have hfa := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_varying_flux_tendsto p hp g.dim_pos
    (fun k => (aseq.fields k).coefficient) gb a
    ((F.limit g data b).G (F.limit g data b).u) aseq.tends hGB
    (fun k => (δs k).val) hδs FA hFA).2
  have hfb := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_varying_flux_tendsto p hp g.dim_pos
    (fun k => (bseq.fields k).coefficient) gb b
    ((F.limit g data b).G (F.limit g data b).u) bseq.tends hGB
    (fun k => (δs k).val) hδs FB hFB).2
  have hE := hfa.sub hfb
  have hL := ((hUA.sub hUB).norm.pow (2 : ℕ)).add ((hGA.sub hGB).norm.pow (2 : ℕ))
  have hR := (hE.norm.pow (2 : ℕ)).const_mul C
  have hineq : ∀ᶠ k in atTop,
      ‖Ua k-Ub k‖ ^ (2 : ℕ) + ‖ga k-gb k‖ ^ (2 : ℕ) ≤ C * ‖FA k-FB k‖ ^ (2 : ℕ) := by
    filter_upwards [hB] with k hk
    have hi := c29_apply_singular_body p g K B C hAll data hq
      (aseq.fields k) (bseq.fields k) hk (δs k) R
    have hgrad := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_norm_raw_sub p (ga k) (gb k)
    have hflux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_crossed_flux_norm p g data
      (aseq.fields k) (bseq.fields k) (δs k) (gb k)
    have hl := congrArg (fun x : ℝ => ‖Ua k-Ub k‖ ^ (2 : ℕ) + x ^ (2 : ℕ)) hgrad
    have hr := congrArg (fun x : ℝ => C * x ^ (2 : ℕ)) hflux
    exact Eq.mp (congrArg₂ (fun x y : ℝ => x ≤ y) hl hr) hi
  have hf := le_of_tendsto_of_tendsto hL hR hineq
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq g ((F.limit g data a).U - (F.limit g data b).U)
  have heq := congrArg (fun x : ℝ => x +
      ‖(F.limit g data a).G (F.limit g data a).u -
        (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ)) hs
  exact Eq.mpr heq hf

/-- One positive constant works for all source families satisfying the source-limit
identification condition, and also controls every admissible regularized source
approximant with background bound `B + 1`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_singular_stability_with_approximants {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F) ∧
      (∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
        ∀ (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g), ‖a.coefficient‖ + ‖b.coefficient‖ ≤ B+1 →
        ∀ (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        let za := R.solution g data a δ
        let zb := R.solution g data b δ
        let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
        let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
        let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
        let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
        let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) gb).toLp
            (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y))
        let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) gb).toLp
            (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y))
        ‖Ua-Ub‖^(2:ℕ) + ‖ga-gb‖^(2:ℕ) ≤ C*‖FA-FB‖^(2:ℕ)) := by
  have hc : ∃ C : ℝ, 0 < C ∧ Wiener.Resolutivity.Obstacle.c29SingularBody p g K (B+1) C :=
    Wiener.Resolutivity.Obstacle.c29_singular_constant p hp g K (B+1) hK (by linarith only [hB])
  let C : ℝ := Classical.choose hc
  have hC : 0 < C := (Classical.choose_spec hc).1
  have hAll : Wiener.Resolutivity.Obstacle.c29SingularBody p g K (B+1) C := (Classical.choose_spec hc).2
  refine ⟨C,hC,?_,?_⟩
  · intro F R hident
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate
    intro data hq a b hab
    let seqs : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a × PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b :=
      Classical.choice (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_smooth_approximation_pair p g a b)
    let aseq := seqs.1
    let bseq := seqs.2
    let δseq (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
      ⟨(1 : NNReal) / ((k : NNReal)+1), by
        simp only [if_pos hp]
        constructor
        · positivity
        · exact (div_le_one₀ (by positivity)).2 (by
            exact_mod_cast (show 1 ≤ k+1 by omega))⟩
    have hδ : Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_diagonal_limits F R hident g data aseq bseq hp δseq hδ
    rcases hd with ⟨idx, _hidx, hδi, hlim⟩
    have hbound : ∀ᶠ k in atTop,
        ‖(aseq.fields k).coefficient‖ + ‖(bseq.fields k).coefficient‖ ≤ B+1 := by
      have ht := aseq.tends.norm.add bseq.tends.norm
      have he := ht.eventually_lt_const (hab.trans_lt (lt_add_one B))
      filter_upwards [he] with k hk
      exact hk.le
    exact Wiener.Resolutivity.Obstacle.c29_singular_limit_at p hp g K (B+1) C hAll F R data hq a b aseq bseq
      (fun k => δseq (idx k)) hδi hbound
      hlim.2.1 hlim.2.2.1 hlim.2.2.2.1 hlim.2.2.2.2.1
  
  · intro data hq a b hab δ R
    let za := R.solution g data a δ
    let zb := R.solution g data b δ
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
    let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
    have hi := Wiener.Resolutivity.Obstacle.c29_apply_singular_body p g K (B+1) C hAll data hq a b hab δ R
    have hgrad := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_norm_raw_sub p ga gb
    have hflux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_crossed_flux_norm p g data a b δ gb
    have hl := congrArg (fun x : ℝ => ‖Ua-Ub‖^(2:ℕ)+x^(2:ℕ)) hgrad
    have hr := congrArg (fun x : ℝ => C*x^(2:ℕ)) hflux
    exact Eq.mp (congrArg₂ (fun x y : ℝ => x ≤ y) hl hr) hi
end Wiener.Resolutivity.Obstacle
end
