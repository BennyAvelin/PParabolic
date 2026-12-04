/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactQComparisonUse
import PParabolic.Regularity.Moser.Cutoff.Time
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Annular.Geometry
import PParabolic.Equation.Analysis.SmoothApproximation.BallMollifierSupport
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology
open Wiener.Comparison Wiener.LocalEnergy.Moser
namespace Wiener.Necessity

private theorem boxContactL_exists_outer_cube_source {n : ℕ}
    (R : ℝ) (clo chi : PParabolic.Space n) (hCint : ∀ i, clo i < chi i)
    (hCube : ∀ i j, chi i - clo i = chi j - clo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    ∃ dlo dhi : PParabolic.Space n, ∃ δ : ℝ,
      0 < δ ∧
      (∀ i, dlo i = clo i - δ ∧ dhi i = chi i + δ) ∧
      (∀ i, dlo i < dhi i) ∧
      (∀ i, dlo i < clo i ∧ chi i < dhi i) ∧
      (∀ i j, dhi i - dlo i = dhi j - dlo j) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hCnonempty : C.Nonempty := by
    let x : PParabolic.Space n := fun i => (clo i + chi i) / 2
    refine ⟨x, ?_⟩
    change ∀ i ∈ Set.univ, x i ∈ Set.Icc (clo i) (chi i)
    intro i _
    dsimp [x]
    constructor <;> linarith [hCint i]
  have hlencont : ContinuousOn (PParabolic.spatialLength (n := n)) C :=
    (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n).continuousOn
  obtain ⟨x₀, hx₀C, hmax⟩ := hCcompact.exists_isMaxOn hCnonempty hlencont
  have hx₀ball : PParabolic.spatialLength x₀ < R := hCball hx₀C
  let M : ℝ := PParabolic.spatialLength x₀
  have hMR : M < R := hx₀ball
  let L : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖ + 1
  have hLpos : 0 < L := by dsimp [L]; positivity
  let ε : ℝ := (R-M)/(2*L)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hLε : L*ε < R-M := by
    have heq : L*ε = (R-M)/2 := by
      dsimp [ε]
      field_simp
    rw [heq]
    linarith
  let dlo : PParabolic.Space n := fun i => clo i-ε
  let dhi : PParabolic.Space n := fun i => chi i+ε
  have hD1 : ∀ i, dlo i < dhi i := by
    intro i
    dsimp [dlo,dhi]
    linarith [(hCint i).le]
  have hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i := by
    intro i
    dsimp [dlo,dhi]
    exact ⟨by linarith, by linarith⟩
  have hD1ball : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R := by
    intro y hy
    have hycoord := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds dlo dhi hy
    let x : PParabolic.Space n := fun i => max (clo i) (min (chi i) (y i))
    have hxC : x ∈ C := by
      change ∀ i ∈ Set.univ, x i ∈ Set.Icc (clo i) (chi i)
      intro i _
      dsimp [x]
      exact ⟨le_max_left _ _, max_le (hCint i).le (min_le_left _ _)⟩
    have hyx (i : Fin n) : |y i-x i| ≤ ε := by
      have hlow := (hycoord i).1
      have hhigh := (hycoord i).2
      dsimp [dlo,dhi] at hlow hhigh
      dsimp [x]
      by_cases hleft : y i < clo i
      · have hmin : min (chi i) (y i) = y i := min_eq_right (le_of_lt
          (lt_of_lt_of_le hleft (hCint i).le))
        have hmax' : max (clo i) (y i) = clo i := max_eq_left (le_of_lt hleft)
        rw [hmin,hmax',abs_le]
        constructor <;> linarith
      · by_cases hright : chi i < y i
        · have hmin : min (chi i) (y i) = chi i := min_eq_left (le_of_lt hright)
          have hmax' : max (clo i) (chi i) = chi i := max_eq_right (hCint i).le
          rw [hmin,hmax',abs_le]
          constructor <;> linarith
        · have hinsideLo : clo i ≤ y i := le_of_not_gt hleft
          have hinsideHi : y i ≤ chi i := le_of_not_gt hright
          rw [min_eq_right hinsideHi, max_eq_right hinsideLo, abs_le]
          constructor <;> linarith
    have hdist : ‖y-x‖ ≤ ε := by
      apply (pi_norm_le_iff_of_nonneg hε.le).2
      intro i
      change ‖y i-x i‖ ≤ ε
      simpa only [Real.norm_eq_abs] using hyx i
    have hLenDiff : PParabolic.spatialLength (y-x) ≤ L*ε := by
      exact (PParabolic.Equation.Internal.spatialLength_le_operatorNorm_mul (y-x)).trans
        (mul_le_mul_of_nonneg_left hdist (le_of_lt hLpos))
    have htriangle : PParabolic.spatialLength y ≤ PParabolic.spatialLength x + PParabolic.spatialLength (y-x) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
      have hv : PParabolic.HilbertVec.ofVec y = PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec (y-x) := by
        ext i
        simp
      rw [hv]
      exact norm_add_le _ _
    have hbound : PParabolic.spatialLength y ≤ M+L*ε := by
      exact htriangle.trans (add_le_add (hmax hxC) hLenDiff)
    change PParabolic.spatialLength y < R
    exact hbound.trans_lt (by linarith)
  have hDcube : ∀ i j, dhi i - dlo i = dhi j - dlo j := by
    intro i j
    dsimp [dlo,dhi]
    nlinarith [hCube i j]
  refine ⟨dlo,dhi,ε,hε,?_,hD1,hcompact,hDcube,hD1ball⟩
  intro i
  simp [dlo,dhi]


private theorem box_contact_source_two_sided_top_tube {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsT : s < T) (hamp : 0 < amp) (hε : 0 < ε) (hεa : ε < amp)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (Dlo Dhi : PParabolic.Space n)
    (hDmargin : ∀ i, Dlo i < lo i ∧ hi i < Dhi i)
    (hDball : closure (PParabolic.Analysis.Comparison.spatialBox Dlo Dhi) ⊆ PParabolic.euclideanBall (n := n) R) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∃ N : Set (PParabolic.Space n), IsOpen N ∧ C ⊆ N ∧
      N ⊆ PParabolic.Analysis.Comparison.spatialBox Dlo Dhi ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
          ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
          PParabolic.balayage p R b ψ (x,t) ≤ (amp : EReal) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  have hCint : ∀ i, lo i < hi i := by
    rcases hCInterior with ⟨x, hxInterior⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hxInterior)
    have hxC : x ∈ C := interior_subset hxInterior
    intro i
    let y : PParabolic.Space n := Function.update x i (x i-r/2)
    have hycoord (j : Fin n) : dist (x j) (y j) < r := by
      by_cases hji : j = i
      · subst j
        simp only [y, Function.update_self, Real.dist_eq]
        have hpos : 0 < r/2 := by linarith
        rw [show x i-(x i-r/2)=r/2 by ring, abs_of_pos hpos]
        linarith
      · have hyj : y j = x j := by simp [y,hji]
        rw [hyj]
        exact (dist_self _).trans_lt hr
    have hdist : dist x y < r := by
      rw [dist_pi_lt_iff hr]
      exact hycoord
    have hyC := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hyi : y i = x i-r/2 := by simp [y]
    have hylo := (hyC i (mem_univ i)).1
    rw [hyi] at hylo
    have hxhi := (hxC i (mem_univ i)).2
    linarith
  let τ : ℝ := (s+T)/2
  have hsτ : s < τ := by dsimp [τ]; linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  let cutoff : Set.Icc s (T+1) → ℝ := fun t =>
    max 0 (min 1 ((t.val-s)/(τ-s)))
  have hcutoffCont : Continuous cutoff := by
    exact (PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous s τ).comp continuous_subtype_val
  have hcutoffMono : Monotone cutoff := by
    intro x y hxy
    change x.val ≤ y.val at hxy
    change max 0 (min 1 ((x.val-s)/(τ-s))) ≤
      max 0 (min 1 ((y.val-s)/(τ-s)))
    apply max_le_max_left
    exact min_le_min_left _
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy s)
        (by positivity : 0 ≤ τ-s))
  have hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0 := by
    dsimp [cutoff]
    exact PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le hsτ le_rfl
  have hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1 := by
    intro t ht
    dsimp [cutoff]
    exact PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge hsτ ht
  have hqComparison :=
    PParabolic.Capacity.Internal.Necessity.box_contact_q_comparison_use_from_source_data hn p hp R b s τ T amp ε
      hR hbs hsτ hτT hamp hε hεa lo hi hCInterior hCube hCball
      cutoff hcutoffCont hcutoffMono hcutoffS hcutoffOne
  rcases hqComparison with ⟨_hCneSource, _hCsideSource, hqComparisonPackage⟩
  obtain ⟨dlo,dhi,σ,N0,φ,t0,ρ,Nε,q,hD1,ht0lower,ht0upper,hρ,hgap,
      hNεopen,hCNε,hNεN0,hNεD1,hφcont,hφcompact,hφone,hφPAll,
      hqcont,hqweak,hbottom,hside,hqLower,hqcmp⟩ := hqComparisonPackage
  let N : Set (PParabolic.Space n) := Nε ∩ PParabolic.Analysis.Comparison.spatialBox Dlo Dhi
  have hNopen : IsOpen N := hNεopen.inter (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen Dlo Dhi)
  have hCN : C ⊆ N := by
    intro x hx
    refine ⟨hCNε hx, ?_⟩
    change ∀ i, Dlo i < x i ∧ x i < Dhi i
    intro i
    have hxi := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hDmargin i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hDmargin i).2⟩
  have hδsource : 0 < t0+ρ-T := by linarith [hgap,hρ]
  have hsigpos : 0 < σ := by linarith [ht0lower,ht0upper]
  have hTmargin : 0 < T-b := by linarith [hbs,hsT]
  let δ : ℝ := min (σ/2) (min ((t0+ρ-T)/2) ((T-b)/2))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδσ : δ < σ := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hsigpos])
  have hδtop : δ < t0+ρ-T := by
    dsimp [δ]
    have hle : min (σ/2) (min ((t0+ρ-T)/2) ((T-b)/2)) ≤ (t0+ρ-T)/2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact lt_of_le_of_lt hle (by linarith [hδsource])
  have hδb : δ < T-b := by
    dsimp [δ]
    have hle : min (σ/2) (min ((t0+ρ-T)/2) ((T-b)/2)) ≤ (T-b)/2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact lt_of_le_of_lt hle (by linarith [hTmargin])
  have hQopen : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hψbound : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, ψ z ≤ amp := by
    intro z hz
    by_cases hzK : z ∈ C ×ˢ Set.Icc s T
    · simp [ψ,hzK]
    · simp [ψ,hzK,hamp.le]
  have hconst : (fun _ : PParabolic.Space n × ℝ => (amp : EReal)) ∈
      PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ :=
    PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) hQopen
      ψ amp hamp.le hψbound
  have hrawUpper (z : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z ≤ (amp : EReal) := by
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val z) ≤ _
    exact iInf_le_of_le ⟨fun _ => (amp : EReal), hconst⟩ le_rfl
  have hEnv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope (PParabolic.Analysis.Comparison.continuationCylinder R b)
    hQopen (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ)
  have hPupper (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      PParabolic.balayage p R b ψ z ≤ (amp : EReal) :=
    (hEnv.2.1 z hz).trans (hrawUpper z)
  have hrawNonneg (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      0 ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
    change (0 : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  have hPnonneg (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      0 ≤ PParabolic.balayage p R b ψ z := by
    change (0 : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z
    exact hEnv.2.2 (fun _ => (0:EReal)) lowerSemicontinuousOn_const
      hrawNonneg z hz
  have htube : ∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
      ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
      PParabolic.balayage p R b ψ (x,t) ≤ (amp : EReal) := by
    intro x hxN t ht
    have hxNε : x ∈ Nε := hxN.1
    have hxDq : x ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hNεD1 (subset_closure hxNε)
    have htQ : b < t := by
      have htlo : T-δ < t := ht.1
      linarith
    have hzQ : (x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      have hxball : x ∈ PParabolic.euclideanBall (n := n) R :=
        hDball (subset_closure hxN.2)
      exact ⟨hxball,htQ⟩
    have hupper := hPupper (x,t) hzQ
    have hlower : ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) := by
      by_cases htBefore : t < T
      · have htInterval : t ∈ Set.Ioo (T-σ) T := by
          constructor
          · have : T-δ < t := ht.1
            linarith [hδσ]
          · exact htBefore
        have hxDqClosure : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := subset_closure hxDq
        have hphi := hφPAll t htInterval x hxDqClosure
        have hxN0 : x ∈ N0 := hNεN0 (subset_closure hxNε)
        have hphiValue : φ x = amp-ε/2 := hφone x hxN0
        rw [hphiValue] at hphi
        exact (EReal.coe_le_coe_iff.mpr (by linarith : amp-ε ≤ amp-ε/2)).trans hphi
      · have htT : T ≤ t := le_of_not_gt htBefore
        have htq : t ∈ Set.Ioo t0 (t0+ρ) := by
          constructor
          · exact lt_of_lt_of_le ht0upper htT
          · have hthi : t < T+δ := ht.2
            linarith [hδtop]
        have hqlo := hqLower x hxNε t ⟨le_trans ht0upper.le htT, le_of_lt htq.2⟩
        have hqcmpx := hqcmp (x,t) ⟨hxDq,htq⟩
        exact (EReal.coe_le_coe_iff.mpr hqlo).trans hqcmpx
    exact ⟨hlower,hupper⟩
  exact ⟨N,hNopen,hCN,fun _ hx => hx.2,δ,hδ,htube⟩

/-- For a rectangular box obstacle, the balayage is close to its height near
the top time on a neighborhood of the box, with a smooth cutoff equal to one
near the box. -/

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_tube_and_spatial_cutoffs {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsT : s < T) (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∃ dlo dhi : PParabolic.Space n,
      (∀ i, dlo i < dhi i) ∧ (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      (∀ i j, dhi i-dlo i = dhi j-dlo j) ∧
      IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) ∧ Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R ∧
      ∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n)) (δ : ℝ) (η : PParabolic.Space n → ℝ),
        IsOpen N ∧ C ⊆ N ∧ N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧ 0 < δ ∧
        (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
          ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
          PParabolic.balayage p R b ψ (x,t) ≤ (amp : EReal)) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ N ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ᶠ x in 𝓝ˢ C, η x = 1) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  have hCside : ∀ i : Fin n, lo i < hi i := by
    rcases hCInterior with ⟨x, hxInterior⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hxInterior)
    have hxC : x ∈ C := interior_subset hxInterior
    intro i
    let y : PParabolic.Space n := Function.update x i (x i-r/2)
    have hycoord (j : Fin n) : dist (x j) (y j) < r := by
      by_cases hji : j = i
      · subst j
        simp only [y, Function.update_self, Real.dist_eq]
        have hpos : 0 < r/2 := by linarith
        rw [show x i-(x i-r/2)=r/2 by ring, abs_of_pos hpos]
        linarith
      · have hyj : y j = x j := by simp [y,hji]
        rw [hyj]
        exact (dist_self _).trans_lt hr
    have hdist : dist x y < r := by
      rw [dist_pi_lt_iff hr]
      exact hycoord
    have hyC := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hyi : y i = x i-r/2 := by simp [y]
    have hylo := (hyC i (mem_univ i)).1
    rw [hyi] at hylo
    have hxhi := (hxC i (mem_univ i)).2
    linarith
  obtain ⟨dlo,dhi,_δ,_hδ,_hfaces,hD,hmargin,hcube,hDball⟩ :=
    Wiener.Necessity.boxContactL_exists_outer_cube_source R lo hi hCside hCube hCball
  refine ⟨dlo,dhi,hD,hmargin,hcube,PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi,
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).isBounded.subset subset_closure,hDball,?_⟩
  intro ε hε
  let ε0 : ℝ := min ε (amp/2)
  have hε0 : 0 < ε0 := lt_min hε (by linarith)
  have hε0a : ε0 < amp := (min_le_right ε (amp/2)).trans_lt (by linarith)
  have hε0le : ε0 ≤ ε := min_le_left ε (amp/2)
  obtain ⟨N,hNopen,hCN,hND,δ,hδ,htube⟩ :=
    Wiener.Necessity.box_contact_source_two_sided_top_tube hn p hp R b s T amp ε0 hR hbs hsT
      hamp hε0 hε0a lo hi hCInterior hCube hCball dlo dhi hmargin hDball
  have hCcompact : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨η,hη,hcη,hsη,hη01,hηone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hCcompact hNopen hCN
  refine ⟨N,δ,η,hNopen,hCN,hND,hδ,?_,hη,hcη,hsη,?_,hηone⟩
  · intro x hx t ht
    have hb := htube x hx t ht
    have hle : ((amp-ε : ℝ) : EReal) ≤ ((amp-ε0 : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact ⟨hle.trans hb.1,hb.2⟩
  · intro x
    exact hη01 x


theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_exists_top_time_cutoffs (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
        tsupport θ ⊆ Set.Ioo (T-2*h) (T+2*h) ∧
        (∀ t ∈ Set.Icc (T-h) (T+h), θ t = 1) ∧
        (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
        (∀ t, |deriv θ t| ≤ C/h) ∧
        (∫ t, deriv θ t) = 0 := by
  obtain ⟨K, hK, hKderiv⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  have hfor : ∀ h : ℝ, 0 < h →
      ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
        tsupport θ ⊆ Set.Ioo (T-2*h) (T+2*h) ∧
        (∀ t ∈ Set.Icc (T-h) (T+h), θ t = 1) ∧
        (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
        (∀ t, |deriv θ t| ≤ (8*K+1)/h) ∧
        (∫ t, deriv θ t) = 0 := by
    intro h hh
    let left : ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (T-(3/2)*h) (T-h)
    let right : ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (T+h) (T+(3/2)*h)
    let θ : ℝ → ℝ := fun t => left t * (1-right t)
    have hleft : ContDiff ℝ (⊤ : ℕ∞) left := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff _ _
    have hright : ContDiff ℝ (⊤ : ℕ∞) right := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff _ _
    have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := by
      exact hleft.mul (contDiff_const.sub hright)
    have hleft0 (t : ℝ) (ht : t ≤ T-(5/4)*h) : left t = 0 := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero (by linarith)
      rw [show ((T-(3/2)*h)+(T-h))/2 = T-(5/4)*h by ring]
      exact ht
    have hright1 (t : ℝ) (ht : T+(3/2)*h ≤ t) : right t = 1 := by
      exact PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by linarith) ht
    have hsupport : Function.support θ ⊆ Set.Icc (T-(5/4)*h) (T+(3/2)*h) := by
      intro t ht
      have hne : θ t ≠ 0 := Function.mem_support.mp ht
      by_contra hout
      rcases (not_and_or.mp hout) with hleft' | hright'
      · have hz := hleft0 t (by linarith)
        simp [θ, hz] at hne
      · have hz := hright1 t (by linarith)
        simp [θ, hz] at hne
    have hθsupport' : tsupport θ ⊆ Set.Icc (T-(5/4)*h) (T+(3/2)*h) :=
      isClosed_Icc.closure_subset_iff.mpr hsupport
    have hθsupport : tsupport θ ⊆ Set.Ioo (T-2*h) (T+2*h) := by
      intro t ht
      rcases hθsupport' ht with ⟨hlt, hrt⟩
      constructor <;> linarith [hh]
    have hcθ : HasCompactSupport θ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport
    have hplateau (t : ℝ) (ht : t ∈ Set.Icc (T-h) (T+h)) : θ t = 1 := by
      have hl : left t = 1 := by
        exact PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by linarith) ht.1
      have hr : right t = 0 := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero (by linarith)
        rw [show ((T+h)+(T+(3/2)*h))/2 = T+(5/4)*h by ring]
        linarith [ht.2]
      simp [θ, hl, hr]
    have hbounds (t : ℝ) : 0 ≤ θ t ∧ θ t ≤ 1 := by
      dsimp [θ]
      have hl := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (T-(3/2)*h) (T-h) t
      have hr := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (T+h) (T+(3/2)*h) t
      constructor
      · exact mul_nonneg hl.1 (sub_nonneg.mpr hr.2)
      · nlinarith [mul_nonneg hl.1 (sub_nonneg.mpr hr.2)]
    have hderiv_formula (t : ℝ) : deriv θ t =
        deriv left t * (1-right t) - left t * deriv right t := by
      change deriv (left * (fun t => 1-right t)) t = _
      have hlD : DifferentiableAt ℝ left t := hleft.differentiable (by norm_num) t
      have hrD : DifferentiableAt ℝ right t := hright.differentiable (by norm_num) t
      rw [deriv_mul hlD (hrD.const_sub 1), deriv_const_sub]
      ring
    have hderivbound (t : ℝ) : |deriv θ t| ≤ (8*K+1)/h := by
      rw [hderiv_formula]
      have hl := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (T-(3/2)*h) (T-h) t
      have hr := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (T+h) (T+(3/2)*h) t
      have hdl := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le (K:=K) (a:=T-(3/2)*h) (b:=T-h) (by linarith [hh]) hKderiv t
      have hdr := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le (K:=K) (a:=T+h) (b:=T+(3/2)*h) (by linarith [hh]) hKderiv t
      have hleftDeriv : |deriv left t| ≤ 4*K/h := by
        rw [show (T-h)-(T-(3/2)*h)=h/2 by ring] at hdl
        change |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (T-(3/2)*h) (T-h)) t| ≤ 4*K/h
        calc
          _ ≤ 2*K/(h/2) := hdl
          _ = 4*K/h := by field_simp; ring
      have hrightDeriv : |deriv right t| ≤ 4*K/h := by
        rw [show (T+(3/2)*h)-(T+h)=h/2 by ring] at hdr
        change |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (T+h) (T+(3/2)*h)) t| ≤ 4*K/h
        calc
          _ ≤ 2*K/(h/2) := hdr
          _ = 4*K/h := by field_simp; ring
      have hfac : |1-right t| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
        linarith [hr.1]
      have hK0 : 0 ≤ K := hK
      have hratio : 0 ≤ 4*K/h := div_nonneg (mul_nonneg (by norm_num) hK0) hh.le
      have hleftabs : |left t| ≤ 1 := by rw [abs_of_nonneg hl.1]; exact hl.2
      calc
        |deriv left t * (1-right t) - left t * deriv right t|
            ≤ |deriv left t| * |1-right t| + |left t| * |deriv right t| := by
              simpa [abs_mul] using
                (abs_sub_le (deriv left t * (1-right t)) (0:ℝ) (left t * deriv right t))
        _ ≤ (4*K/h) * 1 + 1 * (4*K/h) := by
          exact add_le_add
            (mul_le_mul hleftDeriv hfac (abs_nonneg _) hratio)
            (mul_le_mul hleftabs hrightDeriv (abs_nonneg _) (by norm_num))
        _ ≤ (8*K+1)/h := by
          field_simp
          nlinarith [hK0, hh]
    have hderivInt : Integrable (deriv θ) :=
      (hθ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcθ.deriv
    have hθInt : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hcθ
    have hzero : (∫ t, deriv θ t) = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable
        (fun t => (hθ.differentiable (by norm_num) t).hasDerivAt) hderivInt hθInt
    have hK0 : 0 ≤ K := hK
    exact ⟨θ, hθ, hcθ, hθsupport, hplateau, hbounds, hderivbound, hzero⟩

  exact ⟨8*K+1, by linarith [hK], hfor⟩
private theorem box_contact_shrinking_top_time_cutoffs (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ h : ℕ → ℝ, (∀ k, 0 < h k ∧ 2*h k < δ) ∧
      Tendsto h atTop (𝓝 0) ∧ ∃ θ : ℕ → ℝ → ℝ, ∀ k,
        ContDiff ℝ (⊤ : ℕ∞) (θ k) ∧ HasCompactSupport (θ k) ∧
        tsupport (θ k) ⊆ Set.Ioo (T-2*h k) (T+2*h k) ∧
        (∀ t ∈ Set.Icc (T-h k) (T+h k), θ k t = 1) ∧
        (∀ t, 0 ≤ θ k t ∧ θ k t ≤ 1) ∧
        (∀ t, |deriv (θ k) t| ≤ C/h k) ∧
        (∫ t, deriv (θ k) t) = 0 := by
  classical
  obtain ⟨C,hC,hcut⟩ := PParabolic.Capacity.Internal.Necessity.box_contact_exists_top_time_cutoffs T
  refine ⟨C,hC,?_⟩
  intro δ hδ
  let h : ℕ → ℝ := fun k => (δ/4) * (1/((k:ℝ)+1))
  have hh (k : ℕ) : 0 < h k ∧ 2*h k < δ := by
    have hk : (1:ℝ) ≤ (k:ℝ)+1 := by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hdiv : 1/((k:ℝ)+1) ≤ 1 := by
      exact (div_le_one (by positivity)).2 hk
    have hpos : 0 < 1/((k:ℝ)+1) := by positivity
    dsimp [h]
    constructor
    · positivity
    · nlinarith
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0))
  choose θ hθ using fun k => hcut (h k) (hh k).1
  exact ⟨h,hh,hlim,θ,hθ⟩


theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_tube_with_shrinking_cutoffs {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsT : s < T) (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∃ dlo dhi : PParabolic.Space n,
      (∀ i, dlo i < dhi i) ∧ (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      (∀ i j, dhi i-dlo i = dhi j-dlo j) ∧
      IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) ∧ Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R ∧
      ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n)) (δ : ℝ) (η : PParabolic.Space n → ℝ),
        IsOpen N ∧ C ⊆ N ∧ N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧ 0 < δ ∧ b < T-δ ∧ T+δ < T+1 ∧
        (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
          ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
          PParabolic.balayage p R b ψ (x,t) ≤ (amp : EReal)) ∧
        (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
          |(PParabolic.balayage p R b ψ (x,t)).toReal - amp| ≤ ε) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ N ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ᶠ x in 𝓝ˢ C, η x = 1) ∧
        ∃ h : ℕ → ℝ, (∀ k, 0 < h k ∧ 2*h k < δ) ∧
          Tendsto h atTop (𝓝 0) ∧ ∃ θ : ℕ → ℝ → ℝ, ∀ k,
            ContDiff ℝ (⊤ : ℕ∞) (θ k) ∧ HasCompactSupport (θ k) ∧
            tsupport (θ k) ⊆ Set.Ioo (T-2*h k) (T+2*h k) ∧
            (∀ t ∈ Set.Icc (T-h k) (T+h k), θ k t = 1) ∧
            (∀ t, 0 ≤ θ k t ∧ θ k t ≤ 1) ∧
            (∀ t, |deriv (θ k) t| ≤ B/h k) ∧ (∫ t, deriv (θ k) t) = 0 ∧
            (∀ z : PParabolic.Space n × ℝ, η z.1 ≠ 0 → deriv (θ k) z.2 ≠ 0 →
              |(PParabolic.balayage p R b ψ z).toReal - amp| ≤ ε) := by
  obtain ⟨dlo,dhi,hD,hmargin,hcube,hcompact,hbounded,hball,htubes⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_tube_and_spatial_cutoffs hn p hp R b s T amp hR hbs hsT hamp lo hi hCInterior hCube hCball
  obtain ⟨B,hB,hcutoffs⟩ := Wiener.Necessity.box_contact_shrinking_top_time_cutoffs T
  refine ⟨dlo,dhi,hD,hmargin,hcube,hcompact,hbounded,hball,B,hB,?_⟩
  intro ε hε
  obtain ⟨N,δ,η,hN,hCN,hND,hδ,htube,hη,hηc,hηsupp,hηbounds,hηone⟩ := htubes ε hε
  let δ' : ℝ := min δ (min ((T-b)/2) (1/2))
  have hbT : b < T := by linarith
  have hδ' : 0 < δ' := lt_min hδ (lt_min (by linarith) (by norm_num))
  have hδle : δ' ≤ δ := min_le_left _ _
  have hδb : δ' ≤ (T-b)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδone : δ' ≤ (1:ℝ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have htube' : ∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ') (T+δ'),
      ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b
        ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t) ∧
      PParabolic.balayage p R b
        ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t) ≤ (amp : EReal) := by
    intro x hx t ht
    apply htube x hx t
    constructor <;> linarith [ht.1, ht.2]
  have hreal : ∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ') (T+δ'),
      |(PParabolic.balayage p R b
        ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t)).toReal - amp| ≤ ε := by
    intro x hx t ht
    obtain ⟨hl,hu⟩ := htube' x hx t ht
    have htop := ne_of_lt (lt_of_le_of_lt hu (EReal.coe_lt_top amp))
    have hbot := (ne_of_lt (lt_of_lt_of_le (EReal.bot_lt_coe (amp-ε)) hl)).symm
    have heq := EReal.coe_toReal htop hbot
    rw [← heq, EReal.coe_le_coe_iff] at hl hu
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨h,hh,hlim,θ,hθ⟩ := hcutoffs δ' hδ'
  refine ⟨N,δ',η,hN,hCN,hND,hδ',?_,?_,htube',hreal,hη,hηc,hηsupp,hηbounds,hηone,h,hh,hlim,θ,?_⟩
  · linarith
  · linarith
  · intro k
    obtain ⟨hc,hcompact,hs,hplateau,hrange,hderiv,hzero⟩ := hθ k
    refine ⟨hc,hcompact,hs,hplateau,hrange,hderiv,hzero,?_⟩
    intro z hzη hzθ
    have hx : z.1 ∈ N := hηsupp (subset_tsupport η hzη)
    have ht : z.2 ∈ Set.Ioo (T-2*h k) (T+2*h k) :=
      hs (tsupport_deriv_subset (subset_tsupport (deriv (θ k)) hzθ))
    have hsmall := (hh k).2
    apply hreal z.1 hx z.2
    constructor <;> linarith [ht.1,ht.2]

end Wiener.Necessity
end
