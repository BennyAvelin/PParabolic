/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.UpperMainRestoreCoresFixed
public import PParabolic.Boundary.Necessity.RemainderWaitingWitness
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_source_cutoff_pair_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
  ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = w.L → T.threshold = w.Cstar →
  ∀ (a h R₀ : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a → 0 < R₀ →
  ∀ (j : ℕ), 1 ≤ j → ∀ (q : ℝ) (hq : 0 < q), q < a →
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
  let r := PParabolic.intrinsicRadius p.val j q hq
  let t := PParabolic.intrinsicTime j
  let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*t) (-2*t))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E r
  let K := PParabolic.Capacity.Internal.Necessity.innerCore E r
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  ∃ (G O : Set (PParabolic.Space n × ℝ)) (ψ θ : PParabolic.Space n × ℝ → ℝ)
    (hG : IsCompact G) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d),
    F ⊆ interior G ∧ K ⊆ interior O ∧
    G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*t/2) (-3*t/2) ∧
    O ⊆ PParabolic.euclideanBall (2*r) ×ˢ Icc (-9*t/2) (-3*t/2) ∧
    (∃ e : ℝ, 0 < e ∧ ∀ z ∈ G, e ≤ PParabolic.spatialLength z.1) ∧
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
    HasCompactSupport ψ ∧ HasCompactSupport θ ∧
    tsupport ψ ⊆ G ∧ tsupport θ ⊆ O ∧
    (∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) ∧ (∀ z, 0 ≤ θ z ∧ θ z ≤ h) ∧
    (∃ V, IsOpen V ∧ F ⊆ V ∧ EqOn ψ (fun _ => h) V) ∧
    (∃ V, IsOpen V ∧ K ⊆ V ∧ EqOn θ (fun _ => h) V) ∧
    (∀ z ∈ tsupport θ, z.2 < -t) ∧
    (∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
      ENNReal.ofReal ((w.C * w.B₀)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*t^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
    let dO : PParabolic.CapacityDatum n := {d with compactSet := O, isCompact := hO, subset := hOQ}
    (PParabolic.wholeSpaceCapacity hn p O h hO hh).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤ 2*w.Cstar*q*r^n := by
  classical
  dsimp only
  intro T hTL hTC a h R₀ ha hh hha hR₀ j hj q hq hqa hω
  have hdata := w.body.2.2.2.2.1
  obtain ⟨G,hG,hFG,hGbox,hfar,hrhalf,hcap,_hreal⟩ :=
    hdata T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  let r := PParabolic.intrinsicRadius p.val j q hq
  let t := PParabolic.intrinsicTime j
  let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*t) (-2*t))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E r
  have hc : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hFc : IsCompact F := hG.of_isClosed_subset
    ((T.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)).inter
      (isClosed_le continuous_const hc)) (hFG.trans interior_subset)
  have ht : 0 < t := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).1
  obtain ⟨ψ,hψ,hψc,hψs,hψb,hψone,_hψtime⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle F G hFc hFG t h ht hh.le
      (fun z hz => ⟨mem_univ _,(hGbox hz).2⟩)
  have hψnear : ∃ V, IsOpen V ∧ F ⊆ V ∧ EqOn ψ (fun _ => h) V := by
    refine ⟨interior {z | ψ z = h},isOpen_interior,?_,?_⟩
    · intro z hz
      exact mem_interior_iff_mem_nhds.mpr ((eventually_nhdsSet_iff_forall.mp hψone) z hz)
    · intro z hz
      exact (interior_subset (s := {z | ψ z = h})) hz
  obtain ⟨O,hO,hOQ,θ,hKO,hObox,hθ,hθc,hθs,hθb,hθnear,hθtime,hmono,hcore⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_source_core_obstacle_for_data hn p.val p.property T a h R₀ ha hh hha j hj q hq hqa.le hω
  have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
    PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
  have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
  refine ⟨G,O,ψ,θ,hG,hO,hOQ,hFG,?_,hGbox,?_,⟨r/2,hrhalf,hfar⟩,hψ,hθ,hψc,hθc,hψs,hθs,hψb,hθb,hψnear,?_,?_,hcap,hmono,?_⟩
  · simpa only [E,r,t,hball,htime] using hKO
  · simpa only [r,t,htime] using hObox
  · simpa only [E,r,t,hball,htime,Set.EqOn] using hθnear
  · simpa only [t,htime] using hθtime
  · simpa only [hTC] using hcore
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_waiting_projection_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := (w.C * w.B₀)
    ∀ T : PParabolic.IntrinsicData n p.val,
      T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (I : Finset ℕ), (∀ j ∈ I, 1 ≤ j) →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
      let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)))
          (PParabolic.intrinsicRadius p.val j (q j) (hq j))
      let h := a / w.A
      ∀ (G : ℕ → Set (PParabolic.Space n × ℝ))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j ∈ I, F j ⊆ interior (G j)) →
      (∀ j ∈ I, G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ
        Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j)) →
      (∀ j ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ G j, r ≤ PParabolic.spatialLength z.1) →
      (∀ j ∈ I, ∀ R, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) →
      ∀ ψi : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi j)) →
      (∀ j ∈ I, ∀ z, 0 ≤ ψi j z ∧ ψi j z ≤ h) →
      (∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn (ψi j) (fun _ => h) O) →
      (∀ j ∈ I, tsupport (ψi j) ⊆ G j) →
        let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
        let H : ℝ := if I.Nonempty then h else 0
        ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
          tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
          ∃ U : PParabolic.Space n × ℝ → ℝ,
            (∀ T : ℝ,
              let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val
                (3*R₀) H b (max T t₂ + 1) + 3
              ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
                (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                    (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
            U (0,0) = 0 ∧ (∀ z, U z ≤ h) ∧
            ∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn U (fun _ => h) O
 := by
  classical
  intro L Cstar B
  have hwait := w.body.2.2.2.2.2.2
  intro T hTL hTC
  have hCstar : 0 < Cstar := by rw [← hTC]; exact T.threshold_pos
  have hLs : p.val.val < 2 → L = 8 := by
    intro hp; rw [← hTL]; exact T.singular_scale hp
  have hTeq : (⟨T.theta,w.L,w.Cstar,T.isOpen,T.isBounded,T.zero_mem_frontier,
      w.hL,hCstar,hLs⟩ : PParabolic.IntrinsicData n p.val) = T := by
    rcases T with ⟨Θ,scale,threshold,hΘ,hbΘ,hzero,hscale,hthreshold,hsingular⟩
    dsimp only at hTL hTC ⊢
    subst scale
    subst threshold
    rfl
  have hwaitT := hwait T.theta T.isOpen T.isBounded T.zero_mem_frontier hCstar hLs
  rw [hTeq] at hwaitT
  exact hwaitT

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_fixed_finite_obstacles_waiting_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := (w.C * w.B₀)
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/w.A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by have := w.body.2.2.2.2.2.1; linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n) →
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  intro L Cstar B
  have hA : 1 < w.A := w.body.2.2.2.2.2.1
  have hwait := upper_main_waiting_projection_of_witness hn p w
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  intro G O ψ θ hG hO hsite
  let h : ℝ := a/w.A
  have hh : 0 < h := div_pos ha (by linarith)
  have hha : h ≤ a := (div_le_self ha.le (by linarith))
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  let E := fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
    Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
  let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
  let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
  have hgeom (j : ℕ) (hi : j ∈ I) := (hsite j hi).1
  have hψdata (j : ℕ) (hi : j ∈ I) := (hsite j hi).2.1
  have hθdata (j : ℕ) (hi : j ∈ I) := (hsite j hi).2.2.1
  have hψfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (G j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧ ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hG j,?_,(hψdata j hi).1,(hψdata j hi).2.2.1,(hψdata j hi).2.2.2.1⟩
    intro z hz
    have hz' := (hgeom j hi).2.2.1 hz
    exact ⟨hz'.1,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩
  have hθfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (O j) ∧
      O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ tsupport (θ j) ⊆ O j ∧ ∀ z, 0 ≤ θ j z ∧ θ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hO j,?_,(hθdata j hi).1,(hθdata j hi).2.2.1,(hθdata j hi).2.2.2.1⟩
    intro z hz
    have hz' := (hgeom j hi).2.2.2.1 hz
    exact ⟨hz'.1,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩
  obtain ⟨R,hR,b,t₁,t₂,hbt,htt,ht0,hfs,hgs,V,U,hzero,hpin⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_source_band_potentials_with_support hn p R₀ h hR₀ hh.le I r PParabolic.intrinsicTime ψ θ G O hψfinite hθfinite
  have hWG := fun j hi => (hsite j hi).2.2.2.1
  have hWsite := hwait T hTL hTC a R₀ ha hR₀ I hj q hq (fun j hi => ⟨hqa j hi,hω j hi⟩) G hG
    (fun j hi => (hgeom j hi).1) (fun j hi => (hψfinite j hi).2.2.1)
    (fun j hi => (hgeom j hi).2.2.2.2) hWG ψ
    (fun j hi => (hψdata j hi).1) (fun j hi => (hψdata j hi).2.2.2.1)
    (fun j hi => (hψdata j hi).2.2.2.2) (fun j hi => (hψdata j hi).2.2.1)
  obtain ⟨bw,sw₁,sw₂,hbw,hsw,hsw0,hsfw,Vw,hVwpin,hVw0,_⟩ := hWsite
  obtain ⟨hfc,hcompactf,hfb,_⟩ := PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder
    R₀ h hR₀ hh.le I PParabolic.intrinsicTime ψ G hψfinite
  let hw : ℝ := if I.Nonempty then h else 0
  have hhw : 0 ≤ hw := by dsimp [hw]; split <;> positivity
  have hfbw : ∀ z, 0 ≤ (if hi : I.Nonempty then I.sup' hi ψ else 0) z ∧
      (if hi : I.Nonempty then I.sup' hi ψ else 0) z ≤ hw := by
    intro z
    by_cases hi : I.Nonempty
    · simpa only [hw,if_pos hi] using hfb z
    · simp only [hw,if_neg hi,dif_neg hi,Pi.zero_apply,le_refl,and_self]
  have hVeq := PParabolic.Boundary.Internal.Necessity.restoration_pinned_origin_cross_start hn p h hw hh.le hhw
    _ V Vw hfc hcompactf hfb hfbw b (3*R) t₁ t₂ bw (3*R₀) sw₁ sw₂
    (by have := hR₀.trans hR; positivity) hbt htt ht0 (by positivity) hbw hsw hsw0
    hfs hsfw (fun H z hz => ((hpin H).2 z hz).1) hVwpin
  have hV0 : V (0,0) = 0 := hVeq.trans hVw0
  refine ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,?_⟩
  intro H z hz
  exact (hpin H).2 z hz
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_fixed_restore_finite_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := (w.C * w.B₀)
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/w.A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by have := w.body.2.2.2.2.2.1; linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n) →
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      ∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val) := by
  classical
  intro L Cstar B
  obtain ⟨C₀,hC₀,htelescope⟩ := PParabolic.Boundary.Internal.Necessity.restoration_pinned_finite_telescope hn p
  have hA : 1 < w.A := w.body.2.2.2.2.2.1
  have hsource := upper_main_fixed_finite_obstacles_waiting_of_witness hn p w
  let ell : ℝ := (n:ℝ)*(p.val.val-2)+p.val.val
  have hp0 : 0 < p.val.val := by linarith [p.property]
  have hdiff : 0 < p.val.val-2 := sub_pos.mpr p.property
  have hell : 0 < ell := by dsimp [ell]; positivity
  let D : ℝ := (2*w.Cstar)^(p.val.val/ell)
  have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos (by norm_num) (w.body.1.1)) _
  let C : ℝ := C₀*D
  refine ⟨C,mul_pos hC₀ hD,⟨C₀,hC₀,rfl⟩,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  intro G O ψ θ hG hO hsite
  let h : ℝ := a/w.A
  have hh : 0 < h := div_pos ha (by linarith)
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin⟩ :=
    hsource T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω G O ψ θ hG hO hsite
  let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
  let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
  have hψfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (G j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧ ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hG j,?_,(hsite j hi).2.1.1,(hsite j hi).2.1.2.2.1,(hsite j hi).2.1.2.2.2.1⟩
    intro z hz
    have ht := (hsite j hi).1.2.2.1 hz
    exact ⟨ht.1,by linarith [ht.2.1],by linarith [ht.2.2]⟩
  obtain ⟨hfc,hfcompact,hfb,_hdom,_hempty,_b,_t₁,_t₂,_hb,_ht,_hend,_hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh.le I PParabolic.intrinsicTime ψ G hψfinite
  have hθcompact : ∀ j ∈ I, HasCompactSupport (θ j) := fun j hi => (hsite j hi).2.2.1.2.1
  have hθsg (j : ℕ) (hi : j ∈ I) : tsupport (θ j) ⊆ tsupport g := by
    apply closure_mono
    intro z hz
    have hI : I.Nonempty := ⟨j,hi⟩
    have hjg : θ j z ≤ g z := by
      simp only [g,dif_pos hI,Finset.sup'_apply]
      exact Finset.le_sup' (fun j => θ j z) hi
    have hjpos : 0 < θ j z := lt_of_le_of_ne ((hsite j hi).2.2.1.2.2.2.1 z).1 (Ne.symm hz)
    exact ne_of_gt (hjpos.trans_le hjg)
  have hθdata : ∀ j ∈ I, Continuous (θ j) ∧
      (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
      tsupport (θ j) ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      0 < PParabolic.intrinsicTime j ∧ ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j := by
    intro j hi
    exact ⟨(hsite j hi).2.2.1.1.continuous,(hsite j hi).2.2.1.2.2.2.1,
      (hθsg j hi).trans hgs,(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,(hsite j hi).2.2.1.2.2.2.2.2⟩
  have htel := htelescope h b (3*R) t₁ t₂ hh (by have := hR₀.trans hR; positivity) hbt htt ht0
    I PParabolic.intrinsicTime f θ hfc hfcompact hfb hfs hθcompact hθdata V U hV0
    (fun H z hz => (hpin H z hz).1) (fun H z hz => (hpin H z hz).2)
  let cost : ℕ → ℝ := fun j => if hi : j ∈ I then
    (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) h (hθcompact j hi) hh).toReal^(p.val.val/ell) *
      (PParabolic.intrinsicTime j)^(-(n:ℝ)/ell) else 0
  let sourceCost : ℕ → ℝ := fun j => (q j * (r j)^n)^(p.val.val/ell) *
    (PParabolic.intrinsicTime j)^(-(n:ℝ)/ell)
  have hcost (j : ℕ) (hi : j ∈ I) : cost j ≤ D * sourceCost j := by
    obtain ⟨hOQ,hmono,hfinite⟩ := (hsite j hi).2.2.2.2
    have hsupportCap := PParabolic.Boundary.Internal.Necessity.restoration_core_cutoff_support_capacity hn p h (PParabolic.intrinsicTime j) hh
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1 (O j) (hO j) (θ j) (hθcompact j hi)
      (hsite j hi).2.2.1.2.2.1
      (fun z hz => ⟨mem_univ _,((hsite j hi).1.2.2.2.1 hz).2⟩)
    have hcap : (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) h (hθcompact j hi) hh).toReal ≤
        2*w.Cstar * q j * (r j)^n := hsupportCap.trans (hmono.trans hfinite)
    have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hcap (le_of_lt (div_pos hp0 hell))
    have hqmass : 0 ≤ q j * (r j)^n := by
      have hr : 0 < r j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).2.1
      exact mul_nonneg (hq j).le (pow_nonneg hr.le _)
    have heq : (2*w.Cstar * q j * (r j)^n)^(p.val.val/ell) =
        D * (q j * (r j)^n)^(p.val.val/ell) := by
      rw [show 2*w.Cstar * q j * (r j)^n =
        (2*w.Cstar)*(q j*(r j)^n) by ring,
        Real.mul_rpow (by positivity [w.body.1.1]) hqmass]
    have hcost' := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1) (-(n:ℝ)/ell))
    rw [heq] at hcost'
    simpa only [cost,dif_pos hi,sourceCost,mul_assoc] using hcost'
  have hsum : (∑ j ∈ I, cost j) ≤ D * ∑ j ∈ I, sourceCost j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcost
  have hbound : U (0,0) ≤ C * ∑ j ∈ I, sourceCost j := by
    calc
      U (0,0) ≤ C₀ * ∑ j ∈ I, cost j := htel
      _ ≤ C₀ * (D * ∑ j ∈ I, sourceCost j) := mul_le_mul_of_nonneg_left hsum hC₀.le
      _ = C * ∑ j ∈ I, sourceCost j := by dsimp [C]; ring
  have hpower (j : ℕ) (_hi : j ∈ I) := PParabolic.Boundary.Internal.Necessity.restoration_source_radius_power_identities n j p.val p.property (q j) (hq j)
  have hsumEq : (∑ j ∈ I, sourceCost j) = ∑ j ∈ I, q j := by
    apply Finset.sum_congr rfl
    intro j hi
    exact (hpower j hi).2
  refine ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,?_,?_⟩
  · change C * (∑ j ∈ I, sourceCost j) = C * ∑ j ∈ I, q j
    rw [hsumEq]
  · intro j hi
    exact (hpower j hi).1
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_prefix_restore_finite_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := (w.C * w.B₀)
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/w.A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by have := w.body.2.2.2.2.2.1; linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n) →
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) := by
  classical
  intro L Cstar B
  obtain ⟨C,hC,hCshape,hmain⟩ := upper_main_fixed_restore_finite_of_witness hn p w
  refine ⟨C,hC,hCshape,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  intro G O ψ θ hG hO hsite
  have hsite' := fun j hi => hsite j hi
  obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpower⟩ :=
    hmain T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω G O ψ θ hG hO
      (by
        intro j hi
        have hs := hsite' j hi
        have ht : ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j := by
          intro z hz
          have hzO := hs.2.2.1.2.2.1 hz
          have hzT := (hs.1.2.2.2.1 hzO).2.2
          have hsj : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1
          linarith
        exact ⟨hs.1,hs.2.1,⟨hs.2.2.1.1,hs.2.2.1.2.1,hs.2.2.1.2.2.1,
          hs.2.2.1.2.2.2.1,hs.2.2.1.2.2.2.2,ht⟩,hs.2.2.2⟩)
  refine ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpower,?_⟩
  change max (if hi : I.Nonempty then I.sup' hi ψ else 0)
    (if hi : I.Nonempty then I.sup' hi θ else 0) =
    (if hi : I.Nonempty then I.sup' hi (fun j => max (ψ j) (θ j)) else 0)
  by_cases hi : I.Nonempty
  · simp only [dif_pos hi]
    exact PParabolic.Boundary.Internal.Necessity.restoration_paired_max_identity I hi ψ θ
  · simp only [dif_neg hi]
    funext z
    change max (0 : ℝ) 0 = 0
    exact max_self 0

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_fixed_prefix_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := (w.C * w.B₀)
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/w.A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by have := w.body.2.2.2.2.2.1; linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0)
    (∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → q j < a → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        Site G O ψ θ hG hO j) ∧
      ∀ m : ℕ, N ≤ m →
        (∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
        (∀ j ∈ Finset.Icc N m, Site G O ψ θ hG hO j) ∧ Outcome G O ψ θ m) ∧
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      ∀ m : ℕ, N ≤ m →
        (∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
        (∀ j ∈ Finset.Icc N m, Site G O ψ θ hG hO j) → Outcome G O ψ θ m := by
  classical
  intro L Cstar B
  obtain ⟨C,hC,hCshape,hmain⟩ := Wiener.Necessity.upper_main_prefix_restore_finite_of_witness hn p w
  have hA : 1 < w.A := w.body.2.2.2.2.2.1
  refine ⟨C,hC,hCshape,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N hN q hq h r E F K d Site Outcome
  have hh : 0 < h := div_pos ha (by linarith)
  have hha : h ≤ a := div_le_self ha.le (by linarith)
  have happly : ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      ∀ m : ℕ, N ≤ m →
        (∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
        (∀ j ∈ Finset.Icc N m, Site G O ψ θ hG hO j) → Outcome G O ψ θ m := by
    intro G O ψ θ hG hO m _hm hadm hsite
    let I := Finset.Icc N m
    have hj : ∀ j ∈ I, 1 ≤ j := by
      intro j hi
      exact le_trans hN (Finset.mem_Icc.mp hi).1
    have hqa : ∀ j ∈ I, q j < a := fun j hi => (hadm j hi).1
    have hω : ∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j := fun j hi => (hadm j hi).2
    exact hmain T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω G O ψ θ hG hO hsite
  refine ⟨?_,happly⟩
  have hex (j : ℕ) : ∃ (Gj Oj : Set (PParabolic.Space n × ℝ)) (ψj θj : PParabolic.Space n × ℝ → ℝ)
      (hGj : IsCompact Gj) (hOj : IsCompact Oj),
      (N ≤ j ∧ q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
      Site (fun _ => Gj) (fun _ => Oj) (fun _ => ψj) (fun _ => θj)
        (fun _ => hGj) (fun _ => hOj) j := by
    by_cases hg : N ≤ j ∧ q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j
    · obtain ⟨Gj,Oj,ψj,θj,hGj,hOj,hOQ,hFG,hKO,hGB,hOB,hfar,hψs,hθs,hψc,hθc,hψsub,hθsub,hψb,hθb,hψnear,hθnear,_ht,hgrowth,hchain⟩ :=
        Wiener.Necessity.upper_main_source_cutoff_pair_of_witness hn p w T hTL hTC a h R₀ ha hh hha hR₀ j
          (le_trans hN hg.1) (q j) (hq j) hg.2.1 hg.2.2
      refine ⟨Gj,Oj,ψj,θj,hGj,hOj,?_⟩
      intro _
      exact ⟨⟨hFG,hKO,hGB,hOB,hfar⟩,⟨hψs,hψc,hψsub,hψb,hψnear⟩,
        ⟨hθs,hθc,hθsub,hθb,hθnear⟩,hgrowth,hOQ,hchain⟩
    · refine ⟨∅,∅,0,0,isCompact_empty,isCompact_empty,?_⟩
      intro hgood
      exact False.elim (hg hgood)
  choose G O ψ θ hG hO hpoint using hex
  have hsite : ∀ j, N ≤ j → q j < a →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j → Site G O ψ θ hG hO j := by
    intro j hj hqa hω
    simpa only [Site] using hpoint j ⟨hj,hqa,hω⟩
  refine ⟨G,O,ψ,θ,hG,hO,hsite,?_⟩
  intro m hm hadm
  have hs : ∀ j ∈ Finset.Icc N m, Site G O ψ θ hG hO j :=
    fun j hj => hsite j (Finset.mem_Icc.mp hj).1 (hadm j hj).1 (hadm j hj).2
  exact ⟨hs,happly G O ψ θ hG hO m hm hadm hs⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Wiener

theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_witness_constant_identities {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let c₀ := w.c₀
    let η := w.η
    let B₀ := w.B₀
    let C := w.C
    let A := w.A
    let B := C * B₀
    L = w.L ∧ Cstar = w.Cstar ∧ c₀ = w.c₀ ∧ η = w.η ∧
    B₀ = w.B₀ ∧ C = w.C ∧ A = w.A ∧ B = w.C * w.B₀ ∧
    0 < Cstar ∧ 0 < B₀ ∧ 0 < C ∧ 1 < A ∧ ∀ a : ℝ, a / A = a / w.A := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,w.body.1.1,w.body.2.1,
    w.body.2.2.2.1,w.body.2.2.2.2.2.1,fun _ => rfl⟩
end Wiener.Necessity
end
