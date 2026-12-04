/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Regularity.Degenerate.TerminalContinuity
import Mathlib.Tactic
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate


@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Degenerate

private theorem continuousOn_le_of_ae_le {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : ∀ᵐ z ∂volume.restrict U, f z ≤ g z) :
    ∀ z ∈ U, f z ≤ g z := by
  intro z hz
  by_contra hnot
  have hstrict : g z < f z := lt_of_not_ge hnot
  have hfAt : ContinuousAt f z := (hf z hz).continuousAt (hU.mem_nhds hz)
  have hgAt : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hdiff : ContinuousAt (fun y => f y - g y) z := hfAt.sub hgAt
  have hpos : {y | 0 < f y - g y} ∈ 𝓝 z :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hz) hpos)
  have hballU : Metric.ball z r ⊆ U := by
    intro y hy
    exact (hball hy).1
  have hballPos : ∀ y ∈ Metric.ball z r, g y < f y := by
    intro y hy
    exact sub_pos.mp (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball z r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono hballU le_rfl) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hle hy
    exact (not_le_of_gt (hballPos y hy)) hle
  have hzeroU : (volume.restrict (Metric.ball z r)) Set.univ = 0 := by
    simpa using (ae_iff.mp hfalse)
  have hzero : volume (Metric.ball z r) = 0 := by simpa using hzeroU
  exact ((Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hr⟩).ne' hzero)

private theorem continuousOn_eq_of_ae_eq {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᵐ[volume.restrict U] g) :
    ∀ z ∈ U, f z = g z := by
  intro z hz
  apply le_antisymm
  · exact continuousOn_le_of_ae_le U hU f g hf hg (hfg.mono fun _ h => h.le) z hz
  · exact continuousOn_le_of_ae_le U hU g f hg hf (hfg.symm.mono fun _ h => h.le) z hz

private noncomputable def subtypeRawValue_full_boundary_continuity {X : Type*} (S : Set X)
    (f : S → ℝ) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ S then f ⟨x, hx⟩ else 0

private theorem continuousOn_subtypeRawValue {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (f : U → ℝ) (hf : Continuous f) :
    ContinuousOn (subtypeRawValue_full_boundary_continuity U f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  ext z
  simp [subtypeRawValue_full_boundary_continuity]

private theorem subtypeRawValue_ae_eq {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : MeasurableSet U)
    (f : U → ℝ) (g : PParabolic.Space n × ℝ → ℝ)
    (hfg : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z ∈ U, f ⟨z, hz⟩ = g z) :
    subtypeRawValue_full_boundary_continuity U f =ᵐ[volume.restrict U] g := by
  filter_upwards [hfg,ae_restrict_mem hU] with z hz hzU
  simpa [subtypeRawValue_full_boundary_continuity,hzU] using hz hzU

private theorem terminal_approach_value_unique {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (v : U → ℝ) (x : PParabolic.Space n) {b T : ℝ}
    (hbt : b < T) (a₁ a₂ : ℝ)
    (h₁ : ∀ δ : ℝ, 0 < δ → ∃ r H : ℝ, 0 < r ∧ 0 < H ∧
      ∀ z : PParabolic.Space n × ℝ, PParabolic.spatialLength (z.1-x) < r → T-H < z.2 → z.2 < T →
        ∃ hz : z ∈ U, |v ⟨z,hz⟩-a₁| < δ)
    (h₂ : ∀ δ : ℝ, 0 < δ → ∃ r H : ℝ, 0 < r ∧ 0 < H ∧
      ∀ z : PParabolic.Space n × ℝ, PParabolic.spatialLength (z.1-x) < r → T-H < z.2 → z.2 < T →
        ∃ hz : z ∈ U, |v ⟨z,hz⟩-a₂| < δ) :
    a₁ = a₂ := by
  by_contra hne
  have habs : 0 < |a₁-a₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ : ℝ := |a₁-a₂|/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨r₁,H₁,hr₁,hH₁,hclose₁⟩ := h₁ δ hδ
  obtain ⟨r₂,H₂,hr₂,hH₂,hclose₂⟩ := h₂ δ hδ
  let s : ℝ := min (min (H₁/2) (H₂/2)) ((T-b)/2)
  have hs : 0 < s := by
    dsimp [s]
    exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hs₁ : s < H₁ := by
    have hle : s ≤ H₁/2 := by dsimp [s]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hs₂ : s < H₂ := by
    have hle : s ≤ H₂/2 := by dsimp [s]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hsb : s < T-b := by
    have hle : s ≤ (T-b)/2 := by dsimp [s]; exact min_le_right _ _
    linarith
  let z : PParabolic.Space n × ℝ := (x,T-s)
  have hspace₁ : PParabolic.spatialLength (z.1-x) < r₁ := by
    simp [z, PParabolic.Analysis.spatialLength_eq_norm]
    exact hr₁
  have hspace₂ : PParabolic.spatialLength (z.1-x) < r₂ := by
    simp [z, PParabolic.Analysis.spatialLength_eq_norm]
    exact hr₂
  have hbottom₁ : T-H₁ < z.2 := by dsimp [z]; linarith
  have hbottom₂ : T-H₂ < z.2 := by dsimp [z]; linarith
  have htop : z.2 < T := by dsimp [z]; linarith
  obtain ⟨hz₁,hval₁⟩ := hclose₁ z hspace₁ hbottom₁ htop
  obtain ⟨hz₂,hval₂⟩ := hclose₂ z hspace₂ hbottom₂ htop
  have hproof : (⟨z,hz₁⟩ : U) = ⟨z,hz₂⟩ := Subtype.ext rfl
  have hval₂' : |v ⟨z,hz₁⟩-a₂| < δ := by
    simpa only [hproof.symm] using hval₂
  have hdist : |a₁-a₂| < 2*δ := by
    calc
      |a₁-a₂| = |(a₁-v ⟨z,hz₁⟩)+(v ⟨z,hz₁⟩-a₂)| := by congr 1; ring
      _ ≤ |a₁-v ⟨z,hz₁⟩|+|v ⟨z,hz₁⟩-a₂| := abs_add_le _ _
      _ < 2*δ := by
        have hval₁' : |a₁-v ⟨z,hz₁⟩| < δ := by simpa [abs_sub_comm] using hval₁
        nlinarith
  dsimp [δ] at hdist
  nlinarith [habs, hdist]

private theorem exists_terminal_approach_at_original_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 b T F M : ℝ) (hR0 : 0 < R0) (hbt : b < T)
    (hF : 0 ≤ F) (hM : 0 ≤ M)
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |f z| ≤ F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0 ×ˢ Ioo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      Integrable (fun z => f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
          (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) =
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T))
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |u z| ≤ M)
    (v : (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T) → ℝ) (hv : Continuous v)
    (hvae : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T),
      ∀ hz : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T, v ⟨z,hz⟩ = u z)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ PParabolic.euclideanBall R0) :
    ∃ Y : Set (PParabolic.Space n), IsOpen Y ∧ x0 ∈ Y ∧ Y ⊆ PParabolic.euclideanBall R0 ∧
      ∃ c : Y → ℝ, Continuous c ∧
        ∀ (y : Y) (δ : ℝ), 0 < δ → ∃ r H : ℝ, 0 < r ∧ 0 < H ∧
          ∀ z : PParabolic.Space n × ℝ, PParabolic.spatialLength (z.1-y.1) < r → T-H < z.2 → z.2 < T →
            ∃ hz : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T,
              |v ⟨z,hz⟩-c y| < δ := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T
  have hUopen : IsOpen U := by
    simpa [U,PParabolic.spaceTimeCylinder] using (PParabolic.Analysis.isOpen_euclideanBall R0).prod isOpen_Ioo
  obtain ⟨Y,hYopen,hxY,K,cf,θ,ε,σ,R,ω,lo,hi,c,v',hK,hcf,hθ,hε,hθeq,
      hσ,h8σ,hscale,hforceScale,hR,hω,hforce,hamp,hbottom,hv',hUae',
      hwidth,hbounds,hcmem,hscope,hYdomain,hc,hboundsV,happroach⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_uniform_terminal_packet_extension_on_original_data
      hn p hp R0 b T F M hR0 hbt hF hM u f G hEnergy hfmeas hfBound heq huBound x0 hx0
  have hv'raw : ContinuousOn (subtypeRawValue_full_boundary_continuity U v') U :=
    continuousOn_subtypeRawValue U v' hv'
  have hvraw : ContinuousOn (subtypeRawValue_full_boundary_continuity U v) U :=
    continuousOn_subtypeRawValue U v hv
  have hrawEq : subtypeRawValue_full_boundary_continuity U v' =ᵐ[volume.restrict U] subtypeRawValue_full_boundary_continuity U v := by
    filter_upwards [subtypeRawValue_ae_eq U hUopen.measurableSet v' u
        (by simpa [U] using hUae'),
      subtypeRawValue_ae_eq U hUopen.measurableSet v u (by simpa [U] using hvae)] with z h₁ h₂
    exact h₁.trans h₂.symm
  have hvEq := continuousOn_eq_of_ae_eq U hUopen
    (subtypeRawValue_full_boundary_continuity U v') (subtypeRawValue_full_boundary_continuity U v) hv'raw hvraw hrawEq
  refine ⟨Y,hYopen,hxY,?_⟩
  refine ⟨(by intro y hy; exact hYdomain ⟨y,hy⟩),?_⟩
  refine ⟨c,hc,?_⟩
  intro y δ hδ
  obtain ⟨r,H,hr,hH,hnear⟩ := happroach y δ hδ
  refine ⟨r,H,hr,hH,?_⟩
  intro z hspace hbottom' htop
  obtain ⟨hz,hclose⟩ := hnear z hspace hbottom' htop
  have hpoint := hvEq z hz
  have heqv : v' ⟨z,hz⟩ = v ⟨z,hz⟩ := by
    simpa [subtypeRawValue_full_boundary_continuity,U,hz] using hpoint
  exact ⟨hz, by rw [← heqv]; exact hclose⟩

/-- The full lateral and bottom continuity estimate combines bounded forced
energy data with the interior and terminal estimates. -/
theorem _root_.PParabolic.IsWeakForcedSolution.continuous_closure
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 b T F : ℝ) (hR0 : 0 < R0) (hbt : b < T)
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |f z| ≤ F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0 ×ˢ Ioo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      Integrable (fun z => f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
          (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) =
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T))
    (M : ℝ)
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |u z| ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) b T)
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
      (PParabolic.Analysis.isBounded_euclideanBall R0))
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
      (PParabolic.Analysis.isBounded_euclideanBall R0))
    (hEvolution : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
      (PParabolic.Analysis.isBounded_euclideanBall R0) (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp)
      (fun x t _ => f (x,t.val)) P a du)
    (hzero : P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
        (P.interior t : PParabolic.Space n → ℝ)) :
    ∃ V : (closure (PParabolic.euclideanBall R0) ×ˢ Icc b T) → ℝ,
      Continuous V ∧
      (∀ q, |V q| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))) ∧
      (∀ q, q.1.1 ∉ PParabolic.euclideanBall R0 ∨ q.1.2=b → V q=0) ∧
      (∀ ε : ℝ, 0<ε → ∃ δx δt : ℝ, 0<δx ∧ 0<δt ∧
        ∀ q : (closure (PParabolic.euclideanBall (n := n) R0) ×ˢ Icc b T),
          ((∃ y, y∈frontier (PParabolic.euclideanBall (n := n) R0) ∧ dist q.1.1 y<δx) ∨
            q.1.2-b<δt) →
            |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))|<ε) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T),
        ∀ hz : z ∈ PParabolic.euclideanBall R0 ×ˢ Ioo b T,
        V ⟨z, ⟨subset_closure hz.1, ⟨hz.2.1.le,hz.2.2.le⟩⟩⟩ = u z) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R0
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hUopen : IsOpen U := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using (PParabolic.Analysis.isOpen_euclideanBall R0).prod isOpen_Ioo
  have hUpos : 0 < volume U := by
    apply hUopen.measure_pos volume
    refine ⟨(0,(b+T)/2),?_⟩
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R0
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR0
    · constructor <;> linarith
  have hUmeasure_ne : volume.restrict U ≠ 0 := by
    intro hzero'
    have hz : (volume.restrict U) Set.univ = 0 := by simp [hzero']
    have hz' : volume U = 0 := by simpa using hz
    exact (ne_of_gt hUpos) hz'
  let : NeZero (volume.restrict U) := ⟨hUmeasure_ne⟩
  have hfBoundU : ∀ᵐ z ∂volume.restrict U, |f z| ≤ F := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using hfBound
  have huBoundU : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using huBound
  obtain ⟨zf,hzf⟩ := hfBoundU.exists
  have hF : 0 ≤ F := (abs_nonneg (f zf)).trans hzf
  have hM : 0 ≤ M := by
    obtain ⟨zu,hzu⟩ := huBoundU.exists
    exact (abs_nonneg (u zu)).trans hzu
  have hEnergyMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (D ×ˢ Ioo b T) := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) = _
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have huMeas : AEStronglyMeasurable u
      (volume.restrict (D ×ˢ Ioo b T)) := by
    rw [← hEnergyMeasure]
    exact hEnergy.value_memLp.aestronglyMeasurable
  have hcontrol :
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
        |u z| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1) (F*(z.2-b)) :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.bounded_forced_ball_boundary_control_raw
      hn p hp R0 b T F hbt u f hEvolution hzero hfmeas hfBound huMeas hRep
  have hfmeasU : AEStronglyMeasurable f (volume.restrict U) := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using hfmeas
  have hfBoundU' : ∀ᵐ z ∂volume.restrict U, |f z| ≤ F := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using hfBound
  have heqU : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) ∧
      Integrable (fun z => f z*φ.val z) (volume.restrict U) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) =
        ∫ z, f z*φ.val z ∂volume.restrict U := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using heq
  obtain ⟨v,hv,hvAE⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_interior_continuous_representative
      hn p hp R0 b T F M hR0 hbt hF hM u f G (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hEnergy))
      hfmeasU hfBoundU' heqU huBoundU
  have hcontrolU :
      ∀ᵐ z ∂volume.restrict U,
        |u z| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1) (F*(z.2-b)) := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using hcontrol
  let B : PParabolic.Space n × ℝ → ℝ := fun z =>
    min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1) (F*(z.2-b))
  have hBcont : Continuous B := by
    have htor : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1) :=
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R0 F).continuous.comp
        continuous_fst
    have htime : Continuous (fun z : PParabolic.Space n × ℝ => F*(z.2-b)) := by fun_prop
    simpa [B] using htor.min htime
  have hboundAE :
      ∀ᵐ z ∂volume.restrict U,
        |Wiener.LocalEnergy.Degenerate.subtypeRawValue_full_boundary_continuity U v z| ≤ B z := by
    filter_upwards [hcontrolU,Wiener.LocalEnergy.Degenerate.subtypeRawValue_ae_eq U hUopen.measurableSet v u hvAE] with z hcz hrep
    rw [hrep]
    simpa [B] using hcz
  have hvrawcont : ContinuousOn (Wiener.LocalEnergy.Degenerate.subtypeRawValue_full_boundary_continuity U v) U :=
    Wiener.LocalEnergy.Degenerate.continuousOn_subtypeRawValue U v hv
  have hpointRaw := Wiener.LocalEnergy.Degenerate.continuousOn_le_of_ae_le U hUopen
    (fun z => |Wiener.LocalEnergy.Degenerate.subtypeRawValue_full_boundary_continuity U v z|) B hvrawcont.abs hBcont.continuousOn hboundAE
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      |v ⟨z,hz⟩| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1) (F*(z.2-b)) := by
    have hh := hpointRaw z hz
    have heqv : Wiener.LocalEnergy.Degenerate.subtypeRawValue_full_boundary_continuity U v z = v ⟨z,hz⟩ := by
      simp [Wiener.LocalEnergy.Degenerate.subtypeRawValue_full_boundary_continuity,hz]
    simpa [B,heqv] using hh
  have htermData (x : D) := Wiener.LocalEnergy.Degenerate.exists_terminal_approach_at_original_data
      hn p hp R0 b T F M hR0 hbt hF hM u f G hEnergy hfmeas hfBoundU'
      heq huBoundU v hv hvAE x.1 x.2
  choose Y hYopen hY hYsub c hc happ using htermData
  let terminalValue : D → ℝ := fun x => c x ⟨x.1,hY x⟩
  have hterminalSame {x y : D} (hy : y.1 ∈ Y x) :
      c x ⟨y.1,hy⟩ = terminalValue y := by
    simpa [terminalValue] using
      Wiener.LocalEnergy.Degenerate.terminal_approach_value_unique v y.1 hbt
        (c x ⟨y.1,hy⟩) (c y ⟨y.1,hY y⟩)
        (happ x ⟨y.1,hy⟩) (happ y ⟨y.1,hY y⟩)
  have hterminalContinuous : Continuous terminalValue := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hcAt : ContinuousAt (c x) (⟨x.1,hY x⟩ : Y x) :=
      (hc x).continuousAt
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δc,hδc,hcnear⟩ := Metric.continuousAt_iff.mp hcAt ε hε
    have hYsubOpen : IsOpen {y : D | y.1 ∈ Y x} :=
      (hYopen x).preimage continuous_subtype_val
    have hxmem : x ∈ {y : D | y.1 ∈ Y x} := hY x
    obtain ⟨δY,hδY,hYnear⟩ :=
      Metric.mem_nhds_iff.mp (hYsubOpen.mem_nhds hxmem)
    refine ⟨min δY δc, lt_min hδY hδc,?_⟩
    intro y hdist
    have hyY : y.1 ∈ Y x := hYnear (Metric.mem_ball.mpr
      (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hsame := hterminalSame (x := x) (y := y) hyY
    have hdistY : dist (⟨y.1,hyY⟩ : Y x) ⟨x.1,hY x⟩ < δc := by
      simpa only [Subtype.dist_eq] using (lt_of_lt_of_le hdist (min_le_right _ _))
    have hnear := hcnear hdistY
    simpa [terminalValue,hsame] using hnear
  have hterminalBound (x : D) :
      |terminalValue x| ≤ PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F x.1 := by
    by_contra hnot
    have hgt : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F x.1 < |terminalValue x| := lt_of_not_ge hnot
    let δ : ℝ := (|terminalValue x|-PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F x.1)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨r,H,hr,hH,hnear⟩ := happ x ⟨x.1,hY x⟩ δ hδ
    let s : ℝ := min (H/2) ((T-b)/2)
    have hs : 0 < s := by dsimp [s]; exact lt_min (by linarith) (by linarith)
    have hsH : s < H := by dsimp [s]; exact (min_le_left _ _).trans_lt (by linarith)
    have hsb : s < T-b := by dsimp [s]; exact (min_le_right _ _).trans_lt (by linarith)
    let z : PParabolic.Space n × ℝ := (x.1,T-s)
    have hzU : z ∈ U := by
      change x.1 ∈ D ∧ z.2 ∈ Ioo b T
      refine ⟨x.2,?_⟩
      constructor <;> dsimp [z] <;> linarith
    have hspace : PParabolic.spatialLength (z.1-x.1) < r := by
      simp [z,PParabolic.Analysis.spatialLength_eq_norm]
      exact hr
    have hbottom : T-H < z.2 := by dsimp [z]; linarith
    have htop : z.2 < T := by dsimp [z]; linarith
    obtain ⟨hz,hclose⟩ := hnear z hspace hbottom htop
    have htor := (hpoint z hz).trans (min_le_left _ _)
    have htriangle : |terminalValue x| ≤
        |terminalValue x-v ⟨z,hz⟩|+|v ⟨z,hz⟩| := by
      calc
        |terminalValue x| = |(terminalValue x-v ⟨z,hz⟩)+v ⟨z,hz⟩| := by congr 1; ring
        _ ≤ |terminalValue x-v ⟨z,hz⟩|+|v ⟨z,hz⟩| := abs_add_le _ _
    have hclose' : |terminalValue x-v ⟨z,hz⟩| < δ := by
      simpa only [abs_sub_comm] using hclose
    dsimp [δ] at htriangle hclose'
    nlinarith [hgt,htor,htriangle,hclose']
  have htorBoundary {x : PParabolic.Space n} (hxcl : x ∈ closure D) (hxnot : x ∉ D) :
      PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F x = 0 := by
    have hfront : x ∈ frontier D := by
      rw [frontier,(PParabolic.Analysis.isOpen_euclideanBall R0).interior_eq]
      exact ⟨hxcl,hxnot⟩
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_zero_on_frontier p R0 F hfront
  have htorNonneg {x : PParabolic.Space n} (hxcl : x ∈ closure D) :
      0 ≤ PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F x := by
    by_cases hx : x ∈ D
    · exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_nonneg hn p hF
        (by simpa [D] using hx)
    · rw [htorBoundary hxcl hx]
  have hterminalTimeBound (x : D) : |terminalValue x| ≤ F*(T-b) := by
    by_contra hnot
    have hgt : F*(T-b) < |terminalValue x| := lt_of_not_ge hnot
    let δ : ℝ := (|terminalValue x|-F*(T-b))/3
    have hδ : 0<δ := by dsimp [δ]; linarith
    obtain ⟨r,H,hr,hH,hnear⟩ := happ x ⟨x.1,hY x⟩ δ hδ
    let s : ℝ := min (H/2) ((T-b)/2)
    have hs : 0<s := by dsimp [s]; exact lt_min (by linarith) (by linarith)
    have hsH : s<H := by dsimp [s]; exact (min_le_left _ _).trans_lt (by linarith)
    have hsT : s<T-b := by dsimp [s]; exact (min_le_right _ _).trans_lt (by linarith)
    let z : PParabolic.Space n × ℝ := (x.1,T-s)
    have hzU : z∈U := by
      change x.1∈D ∧ z.2∈Ioo b T
      refine ⟨x.2,?_⟩
      constructor <;> dsimp [z] <;> linarith
    have hspace : PParabolic.spatialLength (z.1-x.1)<r := by
      simp [z,PParabolic.Analysis.spatialLength_eq_norm]
      exact hr
    have hbottom : T-H<z.2 := by dsimp [z]; linarith
    have htop : z.2<T := by dsimp [z]; linarith
    obtain ⟨hz,hclose⟩ := hnear z hspace hbottom htop
    have htimeV := (hpoint z hz).trans (min_le_right _ _)
    have htimeV' : |v ⟨z,hz⟩| ≤ F*(T-b) := by
      have hle : F*(z.2-b) ≤ F*(T-b) :=
        mul_le_mul_of_nonneg_left (by dsimp [z]; linarith) hF
      exact htimeV.trans hle
    have htriangle : |terminalValue x| ≤
        |terminalValue x-v ⟨z,hz⟩|+|v ⟨z,hz⟩| := by
      calc
        |terminalValue x| = |(terminalValue x-v ⟨z,hz⟩)+v ⟨z,hz⟩| := by congr 1; ring
        _ ≤ |terminalValue x-v ⟨z,hz⟩|+|v ⟨z,hz⟩| := abs_add_le _ _
    have hclose' : |terminalValue x-v ⟨z,hz⟩|<δ := by
      simpa only [abs_sub_comm] using hclose
    dsimp [δ] at htriangle hclose'
    nlinarith [hgt,htimeV',htriangle,hclose']
  let S : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc b T
  let V : S → ℝ := fun q =>
    if hx : q.1.1 ∈ D then
      if ht : q.1.2 = T then terminalValue ⟨q.1.1,hx⟩ else
        if hb' : q.1.2 = b then 0 else
          v ⟨q.1, ⟨hx, ⟨lt_of_le_of_ne q.2.2.1 (Ne.symm hb'),
            lt_of_le_of_ne q.2.2.2 ht⟩⟩⟩
    else 0
  have hVtime (q : S) (hx : q.1.1 ∈ D) (ht : q.1.2 < T) :
      |V q| ≤ F*(q.1.2-b) := by
    by_cases hb' : q.1.2=b
    · simp [V,hx,hb',ne_of_lt hbt]
    · have hzU : q.1 ∈ U := by
        change q.1.1 ∈ D ∧ q.1.2 ∈ Ioo b T
        exact ⟨hx,⟨lt_of_le_of_ne q.2.2.1 (Ne.symm hb'),ht⟩⟩
      have h := (hpoint q.1 hzU).trans (min_le_right _ _)
      simpa [V,hx,ne_of_lt ht,hb'] using h
  have hVtorsion (q : S) :
      |V q| ≤ PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1 := by
    by_cases hx : q.1.1 ∈ D
    · by_cases ht : q.1.2=T
      · have h := hterminalBound ⟨q.1.1,hx⟩
        simpa [V,hx,ht,terminalValue] using h
      · by_cases hb' : q.1.2=b
        · have hnonneg := htorNonneg q.2.1
          simpa [V,hx,hb',ne_of_lt hbt] using hnonneg
        · have hzU : q.1∈U := by
            change q.1.1∈D ∧ q.1.2∈Ioo b T
            exact ⟨hx,⟨lt_of_le_of_ne q.2.2.1 (Ne.symm hb'),
              lt_of_le_of_ne q.2.2.2 ht⟩⟩
          have h := (hpoint q.1 hzU).trans (min_le_left _ _)
          simpa [V,hx,ht,hb'] using h
    · rw [show V q=0 by simp [V,hx],htorBoundary q.2.1 hx]
      simp
  have hVbound (q : S) :
      |V q| ≤ min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b)) := by
    refine le_min (hVtorsion q) ?_
    by_cases hx : q.1.1∈D
    · by_cases ht : q.1.2=T
      · have h := hterminalTimeBound ⟨q.1.1,hx⟩
        simpa [V,hx,ht] using h
      · exact hVtime q hx (lt_of_le_of_ne q.2.2.2 ht)
    · have hnonneg : 0≤F*(q.1.2-b) :=
        mul_nonneg hF (sub_nonneg.mpr q.2.2.1)
      simpa [V,hx] using hnonneg
  have hVboundary (q : S) (hbd : q.1.1∉D ∨ q.1.2=b) : V q=0 := by
    rcases hbd with hside | hbottom
    · simp [V,hside]
    · by_cases hx : q.1.1∈D
      · simp [V,hx,hbottom,ne_of_lt hbt]
      · simp [V,hx]
  have hDcompact : IsCompact (closure D) := by
    simpa [D,PParabolic.euclideanBall] using
      PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball (0 : PParabolic.Space n) R0
  have htorContinuous : Continuous (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion (n := n) p R0 F) :=
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one (n := n) p R0 F).continuous
  have htorContinuousOn : ContinuousOn (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion (n := n) p R0 F) (closure D) :=
    htorContinuous.continuousOn.mono (subset_univ _)
  have htorUniform : UniformContinuousOn (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion (n := n) p R0 F) (closure D) :=
    hDcompact.uniformContinuousOn_of_continuous htorContinuousOn
  have hUniformBarrierDecay : ∀ ε : ℝ, 0<ε →
      ∃ δx δt : ℝ, 0<δx ∧ 0<δt ∧
        ∀ q : S,
          ((∃ y, y∈frontier D ∧ dist q.1.1 y<δx) ∨ q.1.2-b<δt) →
            |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))|<ε := by
    intro ε hε
    obtain ⟨δ₀,hδ₀,hclose⟩ :=
      Metric.uniformContinuousOn_iff.mp htorUniform ε hε
    let δt : ℝ := ε/(F+1)
    have hδt : 0<δt := by
      dsimp [δt]
      exact div_pos hε (by positivity)
    refine ⟨δ₀/2,δt,half_pos hδ₀,hδt,?_⟩
    intro q hnear
    have htorNonnegQ : 0≤PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1 :=
      htorNonneg q.2.1
    have htimeNonneg : 0≤F*(q.1.2-b) :=
      mul_nonneg hF (sub_nonneg.mpr q.2.2.1)
    have hbarNonneg : 0≤min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b)) :=
      le_min htorNonnegQ htimeNonneg
    rcases hnear with hspace | hbottom
    · obtain ⟨y,hyfront,hxy⟩ := hspace
      have hycl : y∈closure D := frontier_subset_closure hyfront
      have hdist : dist q.1.1 y<δ₀ := by linarith
      have htorClose := hclose q.1.1 q.2.1 y hycl hdist
      have htorY : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F y=0 :=
        PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_zero_on_frontier p R0 F hyfront
      have htorSmall : |PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1|<ε := by
        simpa [Real.dist_eq,htorY] using htorClose
      calc
        |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))| =
            min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b)) := abs_of_nonneg hbarNonneg
        _ ≤ PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1 := min_le_left _ _
        _ = |PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1| := (abs_of_nonneg htorNonnegQ).symm
        _ < ε := htorSmall
    · have htimeSmall : F*(q.1.2-b)<ε := by
        have hmul : F*(q.1.2-b)≤F*δt :=
          mul_le_mul_of_nonneg_left hbottom.le hF
        have hfrac : F/(F+1)<1 := by
          apply (div_lt_one (by positivity)).2
          nlinarith [hF]
        calc
          F*(q.1.2-b) ≤ F*δt := hmul
          _ = ε*(F/(F+1)) := by dsimp [δt]; ring
          _ < ε*1 := mul_lt_mul_of_pos_left hfrac hε
          _ = ε := by ring
      calc
        |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))| =
            min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b)) := abs_of_nonneg hbarNonneg
        _ ≤ F*(q.1.2-b) := min_le_right _ _
        _ < ε := htimeSmall
  have hspatialLengthCont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    have hnorm : Continuous (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVecL n x‖) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have heq : (fun x : PParabolic.Space n => PParabolic.spatialLength x) =
        (fun x => ‖PParabolic.HilbertVec.ofVecL n x‖) := by
      funext x
      rw [PParabolic.HilbertVec.ofVecL_apply,PParabolic.Analysis.spatialLength_eq_norm]
    rw [heq]
    exact hnorm
  have hVcont : Continuous V := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hx : q.1.1 ∈ D
    · by_cases hbq : q.1.2 = b
      · have hVq : V q = 0 := by simp [V,hx,hbq,ne_of_lt hbt]
        let timeMap : S → ℝ := fun y => y.1.2
        have htimeMap : Continuous timeMap := continuous_snd.comp continuous_subtype_val
        have htimeAt : ContinuousAt timeMap q := htimeMap.continuousAt
        apply Metric.continuousAt_iff.mpr
        intro ε hε
        let η : ℝ := min ((T-b)/2) (ε/(F+1))
        have hη : 0 < η := by
          dsimp [η]
          exact lt_min (by linarith) (div_pos hε (by positivity))
        obtain ⟨δ,hδ,hnearTime⟩ := Metric.continuousAt_iff.mp htimeAt η hη
        refine ⟨δ,hδ,?_⟩
        intro q' hdist
        have htimeclose : |q'.1.2-b| < η := by
          simpa [timeMap,hbq,Real.dist_eq] using hnearTime hdist
        have htimegap : q'.1.2-b < η := by
          rw [abs_of_nonneg (sub_nonneg.mpr q'.2.2.1)] at htimeclose
          exact htimeclose
        have htop : q'.1.2 < T := by
          have hηT : η ≤ (T-b)/2 := min_le_left _ _
          linarith
        have hVbound : |V q'| ≤ F*(q'.1.2-b) := by
          by_cases hx' : q'.1.1∈D
          · exact hVtime q' hx' htop
          · simp [V,hx',mul_nonneg hF (sub_nonneg.mpr q'.2.2.1)]
        have hFtime : F*(q'.1.2-b) < ε := by
          have htimeε : q'.1.2-b < ε/(F+1) := lt_of_lt_of_le htimegap (min_le_right _ _)
          have hmul : F*(q'.1.2-b) ≤ F*(ε/(F+1)) :=
            mul_le_mul_of_nonneg_left htimeε.le hF
          have hfrac : F/(F+1) < 1 := by
            apply (div_lt_one (by positivity)).2
            nlinarith [hF]
          calc
            F*(q'.1.2-b) ≤ F*(ε/(F+1)) := hmul
            _ = ε*(F/(F+1)) := by ring
            _ < ε*1 := mul_lt_mul_of_pos_left hfrac hε
            _ = ε := by ring
        rw [hVq,Real.dist_eq,sub_zero]
        exact lt_of_le_of_lt hVbound hFtime
      · by_cases htq : q.1.2 = T
        · have hVq : V q = terminalValue ⟨q.1.1,hx⟩ := by simp [V,hx,htq]
          apply Metric.continuousAt_iff.mpr
          intro ε hε
          let xD : D := ⟨q.1.1,hx⟩
          have hcAt : ContinuousAt (c xD) (⟨xD.1,hY xD⟩ : Y xD) :=
            (hc xD).continuousAt
          obtain ⟨δc,hδc,hcnear⟩ :=
            Metric.continuousAt_iff.mp hcAt (ε/2) (by linarith)
          obtain ⟨r,H,hr,hH,hnearTerm⟩ := happ xD ⟨xD.1,hY xD⟩ (ε/2) (by linarith)
          let Ypre : Set S := {y | y.1.1∈Y xD}
          have hYpreOpen : IsOpen Ypre := by
            exact (hYopen xD).preimage (continuous_fst.comp continuous_subtype_val)
          have hqYpre : q∈Ypre := by change q.1.1∈Y xD; exact hY xD
          obtain ⟨δY,hδY,hballY⟩ :=
            Metric.mem_nhds_iff.mp (hYpreOpen.mem_nhds hqYpre)
          have hspaceMap : Continuous (fun y : S => y.1.1) :=
            continuous_fst.comp continuous_subtype_val
          have hspaceAt : ContinuousAt (fun y : S => y.1.1) q := hspaceMap.continuousAt
          obtain ⟨δx,hδx,hnearX⟩ :=
            Metric.continuousAt_iff.mp hspaceAt δc hδc
          let lengthMap : S → ℝ := fun y => PParabolic.spatialLength (y.1.1-q.1.1)
          have hlengthMap : Continuous lengthMap := by
            have hdiff : Continuous (fun y : S => y.1.1-q.1.1) := hspaceMap.sub continuous_const
            exact hspatialLengthCont.comp hdiff
          have hlengthAt : ContinuousAt lengthMap q := hlengthMap.continuousAt
          obtain ⟨δr,hδr,hnearR⟩ := Metric.continuousAt_iff.mp hlengthAt r hr
          let timeMap : S → ℝ := fun y => y.1.2
          have htimeMap : Continuous timeMap := continuous_snd.comp continuous_subtype_val
          have htimeAt : ContinuousAt timeMap q := htimeMap.continuousAt
          obtain ⟨δt,hδt,hnearT⟩ :=
            Metric.continuousAt_iff.mp htimeAt (H/2) (by linarith)
          let δ : ℝ := min δY (min δx (min δr δt))
          have hδ : 0<δ := by
            dsimp [δ]
            exact lt_min hδY (lt_min hδx (lt_min hδr hδt))
          let δ' : ℝ := min δ δc
          have hδ' : 0<δ' := by dsimp [δ']; exact lt_min hδ hδc
          refine ⟨δ',hδ',?_⟩
          intro q' hdist
          have hdistδ : dist q' q < δ := lt_of_lt_of_le hdist (min_le_left _ _)
          have hq'Y : q'.1.1∈Y xD := hballY (Metric.mem_ball.mpr
            (lt_of_lt_of_le hdistδ (min_le_left _ _)))
          have hδx' : δ ≤ δx :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hδr' : δ ≤ δr :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have hδt' : δ ≤ δt :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have hdistX : dist q' q < δx := lt_of_lt_of_le hdistδ hδx'
          have hdistR : dist q' q < δr := lt_of_lt_of_le hdistδ hδr'
          have hdistT : dist q' q < δt := lt_of_lt_of_le hdistδ hδt'
          have hspaceClose : dist q'.1.1 q.1.1 < δc := hnearX hdistX
          have hlenClose : PParabolic.spatialLength (q'.1.1-q.1.1)<r := by
            simpa [lengthMap,Real.dist_eq,PParabolic.Analysis.spatialLength_eq_norm] using hnearR hdistR
          have htimeClose : |q'.1.2-T|<H/2 := by
            have h' := hnearT hdistT
            simpa [timeMap,htq,Real.dist_eq] using h'
          by_cases ht' : q'.1.2=T
          · have hx' : q'.1.1∈D := hYsub xD hq'Y
            let yD : D := ⟨q'.1.1,hx'⟩
            have hsame := hterminalSame (x := xD) (y := yD) hq'Y
            have hVq' : V q' = c xD ⟨q'.1.1,hq'Y⟩ := by
              simpa [V,hx',ht'] using hsame.symm
            have hcenterDist : dist (⟨q'.1.1,hq'Y⟩ : Y xD) ⟨xD.1,hY xD⟩ < δc := by
              simpa only [Subtype.dist_eq] using hspaceClose
            have hclose := hcnear hcenterDist
            rw [hVq,hVq']
            have hhalf : ε/2 ≤ ε := by linarith
            exact lt_of_lt_of_le hclose hhalf
          · have htimeClose' : |q'.1.2-T|<H/2 := by
              simpa [abs_sub_comm] using htimeClose
            have hbottom : T-H<q'.1.2 := by
              have hlow := (abs_lt.mp htimeClose').1
              linarith
            have htop' : q'.1.2<T := by
              have hle : q'.1.2≤T := q'.2.2.2
              exact lt_of_le_of_ne hle ht'
            obtain ⟨hzU,hclose⟩ := hnearTerm q'.1 hlenClose hbottom htop'
            have hx' : q'.1.1∈D := hzU.1
            have hneB : q'.1.2≠b := ne_of_gt hzU.2.1
            have hVq' : V q'=v ⟨q'.1,hzU⟩ := by
              simp [V,hx',ht',hneB]
            rw [hVq,hVq']
            have habs : |v ⟨q'.1,hzU⟩-terminalValue xD|<ε/2 := by
              simpa [terminalValue] using hclose
            rw [Real.dist_eq]
            have hsmall : ε/2 ≤ ε := by linarith
            exact lt_of_lt_of_le (by simpa [abs_sub_comm] using habs) hsmall
        · have htimeBottom : b < q.1.2 :=
            lt_of_le_of_ne q.2.2.1 (Ne.symm hbq)
          have htimeTop : q.1.2 < T :=
            lt_of_le_of_ne q.2.2.2 htq
          have hzU : q.1 ∈ U := by
            change q.1.1∈D ∧ q.1.2∈Ioo b T
            exact ⟨hx,⟨htimeBottom,htimeTop⟩⟩
          let qU : U := ⟨q.1,hzU⟩
          have hVq : V q = v qU := by simp [V,hx,htq,hbq,qU]
          let Upre : Set S := {y | y.1∈U}
          have hUpreOpen : IsOpen Upre := hUopen.preimage continuous_subtype_val
          have hqUpre : q∈Upre := hzU
          obtain ⟨δU,hδU,hballU⟩ :=
            Metric.mem_nhds_iff.mp (hUpreOpen.mem_nhds hqUpre)
          have hvAt : ContinuousAt v qU := hv.continuousAt
          apply Metric.continuousAt_iff.mpr
          intro ε hε
          obtain ⟨δv,hδv,hvnear⟩ := Metric.continuousAt_iff.mp hvAt ε hε
          let δ : ℝ := min δU δv
          have hδ : 0<δ := by dsimp [δ]; exact lt_min hδU hδv
          refine ⟨δ,hδ,?_⟩
          intro q' hdist
          have hdistU : dist q' q < δU :=
            lt_of_lt_of_le hdist (min_le_left _ _)
          have hq'U : q'.1∈U := hballU (Metric.mem_ball.mpr hdistU)
          let qU' : U := ⟨q'.1,hq'U⟩
          have htop' : q'.1.2<T := hq'U.2.2
          have hbottom' : b<q'.1.2 := hq'U.2.1
          have hVq' : V q'=v qU' := by simp [V,hq'U.1,ne_of_lt htop',ne_of_gt hbottom',qU']
          have hdistV : dist qU' qU < δv := by
            have hsmall : dist q' q < δv :=
              lt_of_lt_of_le hdist (min_le_right _ _)
            simpa only [Subtype.dist_eq] using hsmall
          have hnear := hvnear hdistV
          rw [hVq,hVq']
          simpa using hnear
    · have hxcl : q.1.1∈closure D := q.2.1
      have hnot : q.1.1∉D := hx
      have hVq : V q=0 := by simp [V,hx]
      have htorAt : ContinuousAt
          (fun y : S => PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F y.1.1) q := by
        have htorMap : Continuous (fun y : S => PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F y.1.1) :=
          (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R0 F).continuous.comp
            (continuous_fst.comp continuous_subtype_val)
        exact htorMap.continuousAt
      have htorq : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1=0 := htorBoundary hxcl hnot
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp htorAt ε hε
      refine ⟨δ,hδ,?_⟩
      intro q' hdist
      have htorNonneg' : 0≤PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q'.1.1 :=
        le_trans (abs_nonneg (V q')) (hVtorsion q')
      calc
        dist (V q') (V q) = |V q'| := by rw [hVq,Real.dist_eq,sub_zero]
        _ ≤ PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q'.1.1 := hVtorsion q'
        _ = dist (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q'.1.1) (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) := by
          rw [htorq,Real.dist_eq,sub_zero,abs_of_nonneg htorNonneg']
        _ < ε := hnear hdist
  refine ⟨V,hVcont,hVbound,hVboundary,hUniformBarrierDecay,?_⟩
  filter_upwards [hvAE,ae_restrict_mem hUopen.measurableSet] with z hzU hz
  have hzProduct : z ∈ PParabolic.euclideanBall R0 ×ˢ Ioo b T := by
    simpa [U,PParabolic.spaceTimeCylinder,D] using hz
  let q : S := ⟨z,⟨subset_closure hzProduct.1,⟨hzProduct.2.1.le,hzProduct.2.2.le⟩⟩⟩
  have hVq : V q=v ⟨z,by simpa [U,PParabolic.spaceTimeCylinder,D] using hz⟩ := by
    have htimeT : z.2 ≠ T := ne_of_lt hzProduct.2.2
    have htimeB : z.2 ≠ b := ne_of_gt hzProduct.2.1
    simp [V,q,PParabolic.spaceTimeCylinder,D,hzProduct.1,htimeT,htimeB]
  intro hz
  rw [hVq]
  exact hzU (by simpa [U,PParabolic.spaceTimeCylinder,D] using hzProduct)

end Wiener.LocalEnergy.Degenerate

