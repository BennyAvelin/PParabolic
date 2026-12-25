/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContact
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactSiblingUses
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.BoxUnionLiftedSolutionFamilies
public import PParabolic.Supersolutions.Comparison.IntrinsicTransport
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Regularity.Annular.Geometry
import PParabolic.Equation.Analysis.SmoothApproximation.BallMollifierSupport
import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology
open Wiener.Comparison
namespace Wiener.Necessity

private theorem boxContactLWeight_continuous {n : ℕ}
    (lo hi clo chi : PParabolic.Space n) :
    Continuous (fun x : PParabolic.Space n =>
      ∏ i ∈ (Finset.univ : Finset (Fin n)),
        (max 0 (min 1 ((x i - lo i)/(clo i-lo i)))) *
        (max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))))) := by
  apply continuous_finsetProd Finset.univ
  intro i hiI
  exact (PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous _ _).comp (continuous_apply i) |>.mul
    ((PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous _ _).comp (continuous_neg.comp (continuous_apply i)))

private theorem boxContactLWeight_eq_one_of_mem {n : ℕ}
    (lo hi clo chi x : PParabolic.Space n)
    (hlo : ∀ i, lo i < clo i) (hhi : ∀ i, chi i < hi i)
    (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))) :
    (∏ i ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x i - lo i)/(clo i-lo i)))) *
      (max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i))))) ) = 1 := by
  apply Finset.prod_eq_one
  intro i hiI
  have hx_i := hx i (mem_univ i)
  rw [PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge (hlo i) hx_i.1,
      PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge (by linarith [hhi i]) (by linarith [hx_i.2])]
  norm_num

private theorem boxContactLWeight_eq_zero_lower {n : ℕ}
    (lo hi clo chi x : PParabolic.Space n) (i : Fin n)
    (hlo : lo i < clo i) (hx : x i ≤ lo i) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x j - lo j)/(clo j-lo j)))) *
      (max 0 (min 1 (((-x j)-(-hi j))/((-chi j)-(-hi j))))) ) = 0 := by
  apply Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i)
  rw [PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le hlo hx]
  simp

private theorem boxContactLWeight_eq_zero_upper {n : ℕ}
    (lo hi clo chi x : PParabolic.Space n) (i : Fin n)
    (hhi : chi i < hi i) (hx : hi i ≤ x i) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x j - lo j)/(clo j-lo j)))) *
      (max 0 (min 1 (((-x j)-(-hi j))/((-chi j)-(-hi j))))) ) = 0 := by
  apply Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i)
  rw [PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le (l := -hi i) (h := -chi i) (t := -x i)
    (by linarith [hhi]) (by linarith)]
  simp

private theorem boxContactLWeight_range {n : ℕ}
    (lo hi clo chi : PParabolic.Space n) (x : PParabolic.Space n) :
    0 ≤ (∏ i ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x i - lo i)/(clo i-lo i)))) *
      (max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))))) ∧
    (∏ i ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x i - lo i)/(clo i-lo i)))) *
      (max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))))) ≤ 1 := by
  constructor
  · apply Finset.prod_nonneg
    intro i hiI
    exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
  · apply Finset.prod_le_one₀
    · intro i hiI
      exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
    · intro i hiI
      have hfirst : max 0 (min 1 ((x i-lo i)/(clo i-lo i))) ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      have hsecond : max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))) ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      calc
        max 0 (min 1 ((x i-lo i)/(clo i-lo i))) *
            max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))) ≤
            1 * max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))) :=
          mul_le_mul_of_nonneg_right hfirst (le_max_left _ _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hsecond (by norm_num)
        _ = 1 := by ring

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


private theorem boxContact_annular_E1_source_for_cutoff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (_hC : ∀ i, clo i ≤ chi i)
    (hCint : ∀ i, clo i < chi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (s T amp τ : ℝ) (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let D1 := PParabolic.Analysis.Comparison.spatialBox dlo dhi
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let G := D1 \ C
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn w (closure G ×ˢ Set.Icc s (T+1)) ∧
      PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) w ∧
      (∀ x ∈ closure G, w (x,s) = 0) ∧
      (∀ x ∈ frontier G, x ∈ C → ∀ t (ht : t ∈ Set.Icc s (T+1)),
        w (x,t) = amp * cutoff ⟨t, ht⟩) ∧
      (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v (closure G ×ˢ Set.Icc s (T+1)) →
        PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) v →
        (∀ x ∈ closure G, v (x,s) = 0) →
        (∀ x ∈ frontier G, x ∈ C → ∀ t (ht : t ∈ Set.Icc s (T+1)),
          v (x,t) = amp * cutoff ⟨t, ht⟩) →
        (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1), v (x,t) = 0) →
        ∀ z ∈ closure G ×ˢ Set.Icc s (T+1), v z = w z) ∧
      (∀ z ∈ closure G ×ˢ Set.Icc s (T+1), 0 ≤ w z ∧ w z ≤ amp) := by
  classical
  let D1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (clo i) (chi i))
  let G : Set (PParabolic.Space n) := D1 \ C
  let K : Set (PParabolic.Space n × ℝ) := closure G ×ˢ Set.Icc s (T+1)
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure G ×ˢ {s}) ∪ (frontier G ×ˢ Set.Icc s (T+1))
  have hD1open : IsOpen D1 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hCeq : PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox clo chi = C := by
    ext x
    change (∀ i, clo i ≤ x i ∧ x i ≤ chi i) ↔
      (∀ i ∈ Set.univ, x i ∈ Set.Icc (clo i) (chi i))
    simp only [mem_univ, true_implies, mem_Icc]
  have hGeq : PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus dlo dhi clo chi = G := by
    change (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox clo chi) = _
    rw [hCeq]
  have hprod := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_dirichlet_source hn p hp dlo dhi clo chi
    hD1 hCint hcompact s (T+1) (by linarith)
  dsimp only at hprod
  rw [hGeq] at hprod
  have hPtime (z : PParabolic.Space n × ℝ) (hz : z ∈ P) : z.2 ∈ Set.Icc s (T+1) := by
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨_, ht⟩
      have ht' : z.2 = s := by simpa using ht
      rw [ht']
      exact ⟨le_rfl, by linarith⟩
    · exact hlateral.2
  let tMap : P → Set.Icc s (T+1) := fun z => ⟨z.val.2, hPtime z.val z.property⟩
  let xMap : P → PParabolic.Space n := fun z => z.val.1
  let W : PParabolic.Space n → ℝ := fun x =>
    ∏ i ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x i - dlo i)/(clo i-dlo i)))) *
      (max 0 (min 1 (((-x i)-(-dhi i))/((-chi i)-(-dhi i)))) )
  let data : P → ℝ := fun z => amp * cutoff (tMap z) * W (xMap z)
  have hWcont : Continuous W := by
    dsimp [W]
    exact boxContactLWeight_continuous dlo dhi clo chi
  have hχreal : Continuous (fun t : Set.Icc s (T+1) => cutoff t) := hcutoffCont
  have htMapCont : Continuous tMap := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val
  have hxMapCont : Continuous xMap := continuous_fst.comp continuous_subtype_val
  have hdataCont : Continuous data := by
    dsimp [data]
    exact continuous_const.mul (hχreal.comp htMapCont) |>.mul
      (hWcont.comp hxMapCont)
  have hWone (x : PParabolic.Space n) (hx : x ∈ C) : W x = 1 := by
    dsimp [W, C] at *
    exact boxContactLWeight_eq_one_of_mem dlo dhi clo chi x
      (fun i => (hcompact i).1) (fun i => (hcompact i).2) hx
  have hfront : ∀ x ∈ frontier G, x ∈ C ∨ x ∈ frontier D1 := by
    intro x hx
    have hxclD : x ∈ closure D1 :=
      closure_mono (show G ⊆ D1 from fun _ hz => hz.1) (frontier_subset_closure hx)
    rw [hGopen.frontier_eq] at hx
    by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · have hxnotD : x ∉ D1 := by
        intro hxD
        exact hx.2 ⟨hxD, hxC⟩
      exact Or.inr (by rw [hD1open.frontier_eq]; exact ⟨hxclD, hxnotD⟩)
  have hWouter (x : PParabolic.Space n) (hx : x ∈ frontier D1) : W x = 0 := by
    have hxcl : x ∈ closure D1 := frontier_subset_closure hx
    have hxnot : x ∉ D1 := by
      rw [hD1open.frontier_eq] at hx
      exact hx.2
    have hxcoords : ∀ i, dlo i ≤ x i ∧ x i ≤ dhi i := by
      let B : Set (PParabolic.Space n) := ⋂ i : Fin n, {y : PParabolic.Space n | y i ∈ Set.Icc (dlo i) (dhi i)}
      have hclosed : IsClosed B := by
        dsimp [B]
        apply isClosed_iInter
        intro i
        exact isClosed_Icc.preimage (continuous_apply i)
      have hsubset : D1 ⊆ B := by
        intro y hy
        apply mem_iInter.mpr
        intro i
        exact ⟨(hy i).1.le, (hy i).2.le⟩
      have hclosure := closure_minimal hsubset hclosed hxcl
      intro i
      exact mem_iInter.mp hclosure i
    have hnotall : ¬ ∀ i, dlo i < x i ∧ x i < dhi i := by
      intro hh
      exact hxnot hh
    obtain ⟨i, hi⟩ := not_forall.mp hnotall
    rcases not_and_or.mp hi with hlo' | hhi'
    · exact boxContactLWeight_eq_zero_lower dlo dhi clo chi x i
        (hcompact i).1 (le_of_not_gt hlo')
    · exact boxContactLWeight_eq_zero_upper dlo dhi clo chi x i
        (hcompact i).2 (le_of_not_gt hhi')
  let f : C(P, ℝ) := ⟨data, hdataCont⟩
  obtain ⟨w, hwcont, hwWeak, hwtrace, hwuniq⟩ := hprod.1 f
  have hwtrace' (z : PParabolic.Space n × ℝ) (hz : z ∈ P) :
      w z = data ⟨z, hz⟩ := by
    simpa [f] using hwtrace z hz
  have hbottom (x : PParabolic.Space n) (hx : x ∈ closure G) : w (x,s) = 0 := by
    have hzP : (x,s) ∈ P := Or.inl ⟨hx, rfl⟩
    have hzK : (x,s) ∈ K := ⟨hx, ⟨le_rfl, by linarith⟩⟩
    have h := hwtrace' (x,s) hzP
    dsimp [data, tMap, xMap] at h
    rw [hcutoffS] at h
    simpa using h
  have hinner (x : PParabolic.Space n) (hx : x ∈ frontier G) (hxC : x ∈ C)
      (t : ℝ) (ht : t ∈ Set.Icc s (T+1)) :
      w (x,t) = amp * cutoff ⟨t, ht⟩ := by
    have hzP : (x,t) ∈ P := Or.inr ⟨hx, ht⟩
    have h := hwtrace' (x,t) hzP
    dsimp [data, tMap, xMap] at h
    rw [hWone x hxC] at h
    simpa using h
  have houter (x : PParabolic.Space n) (hx : x ∈ frontier G) (hxC : x ∉ C)
      (t : ℝ) (ht : t ∈ Set.Icc s (T+1)) : w (x,t) = 0 := by
    have hxD : x ∈ frontier D1 := (hfront x hx).resolve_left hxC
    have hzP : (x,t) ∈ P := Or.inr ⟨hx, ht⟩
    have h := hwtrace' (x,t) hzP
    dsimp [data, tMap, xMap] at h
    rw [hWouter x hxD] at h
    simp [h]
  have huniq : ∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
      PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) v →
      (∀ x ∈ closure G, v (x,s) = 0) →
      (∀ x ∈ frontier G, x ∈ C → ∀ t (ht : t ∈ Set.Icc s (T+1)),
        v (x,t) = amp * cutoff ⟨t, ht⟩) →
      (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1), v (x,t) = 0) →
      ∀ z ∈ K, v z = w z := by
    intro v hvcont hvWeak hvbottom hvinner hvouter z hz
    have hvtrace : ∀ (z : PParabolic.Space n × ℝ) (hzP : z ∈ P),
        v z = data ⟨z, hzP⟩ := by
      intro z hzP
      have hzP0 := hzP
      rcases hzP with hbottom' | hlateral
      · rcases hbottom' with ⟨hx, ht⟩
        have ht' : z.2 = s := by simpa using ht
        have hz' : (z.1,s) ∈ P := Or.inl ⟨hx,rfl⟩
        have hzEq : z = (z.1,s) := Prod.ext rfl ht'
        have hsub : (⟨z,hzP0⟩ : P) = ⟨(z.1,s),hz'⟩ := by
          apply Subtype.ext
          exact hzEq
        calc
          v z = v (z.1,s) := by rw [hzEq]
          _ = 0 := hvbottom _ hx
          _ = data ⟨(z.1,s),hz'⟩ := by simp [data, tMap, xMap, hcutoffS]
          _ = data ⟨z,hzP0⟩ := by rw [← hsub]
      · rcases hlateral with ⟨hx, ht⟩
        by_cases hxC : z.1 ∈ C
        · rw [hvinner z.1 hx hxC z.2 ht]
          simp [data, tMap, xMap, hWone z.1 hxC]
        · rw [hvouter z.1 hx hxC z.2 ht]
          have hxD : z.1 ∈ frontier D1 := (hfront z.1 hx).resolve_left hxC
          simp [data, tMap, xMap, hWouter z.1 hxD]
    have heq := hwuniq v hvcont hvWeak hvtrace z hz
    exact heq
  have hzero := PParabolic.Equation.Internal.Comparison.constant_parabolic p (G ×ˢ Set.Ioo s (T+1)) (0:ℝ)
  have hampPara := PParabolic.Equation.Internal.Comparison.constant_parabolic p (G ×ˢ Set.Ioo s (T+1)) amp
  have hWrange (x : PParabolic.Space n) : 0 ≤ W x ∧ W x ≤ 1 := by
    dsimp [W]
    exact boxContactLWeight_range dlo dhi clo chi x
  have hcutoffRange (t : Set.Icc s (T+1)) : 0 ≤ cutoff t ∧ cutoff t ≤ 1 := by
    have hleft : (⟨s, ⟨le_rfl, by linarith⟩⟩ : Set.Icc s (T+1)) ≤ t :=
      Subtype.mk_le_mk.mpr t.property.1
    have hright : t ≤ (⟨T+1, ⟨by linarith, le_rfl⟩⟩ : Set.Icc s (T+1)) :=
      Subtype.mk_le_mk.mpr t.property.2
    have hlo := hcutoffMono hleft
    have hhi := hcutoffMono hright
    have hone := hcutoffOne ⟨T+1, ⟨by linarith, le_rfl⟩⟩ (by linarith)
    rw [hcutoffS] at hlo
    rw [hone] at hhi
    exact ⟨hlo, hhi⟩
  have hfRange (z : P) : 0 ≤ data z ∧ data z ≤ amp := by
    have hc := hcutoffRange (tMap z)
    have hw := hWrange (xMap z)
    constructor
    · exact mul_nonneg (mul_nonneg hamp.le hc.1) hw.1
    · calc
        amp * cutoff (tMap z) * W (xMap z) ≤ amp * cutoff (tMap z) * 1 :=
          mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hamp.le hc.1)
        _ = amp * cutoff (tMap z) := by ring
        _ ≤ amp * 1 := mul_le_mul_of_nonneg_left hc.2 hamp.le
        _ = amp := by ring
  have hnonneg : ∀ z ∈ P, (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) z ≤ w z := by
    intro z hz
    rw [hwtrace' z hz]
    exact hfRange ⟨z,hz⟩ |>.1
  have hleamp : ∀ z ∈ P, w z ≤ (fun _ : PParabolic.Space n × ℝ => amp) z := by
    intro z hz
    rw [hwtrace' z hz]
    exact hfRange ⟨z,hz⟩ |>.2
  have hnonnegK := hprod.2 (fun _ => (0:ℝ)) w continuousOn_const hwcont
    hzero.2 hwWeak hnonneg
  have hleampK := hprod.2 w (fun _ => amp) hwcont continuousOn_const
    hwWeak hampPara.2 hleamp
  refine ⟨w, hwcont, hwWeak, hbottom, hinner, houter, ?_, ?_⟩
  · intro v hvcont hvWeak hvbottom hvinner hvouter z hz
    exact huniq v hvcont hvWeak hvbottom hvinner hvouter z hz
  · intro z hz
    exact ⟨hnonnegK z hz, hleampK z hz⟩

private theorem boxContact_rectangularAnnulus_finite_coordinate_union {n : ℕ}
    (dlo dhi lo hi : PParabolic.Space n) (hCint : ∀ i, lo i < hi i)
    (hcompact : ∀ i, dlo i < lo i ∧ hi i < dhi i) :
    PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)) =
      ⋃ j : Fin n × Bool,
        PParabolic.Analysis.Comparison.spatialBox
          (fun k => if k = j.1 then if j.2 then dlo k else hi k else dlo k)
          (fun k => if k = j.1 then if j.2 then lo k else dhi k else dhi k) := by
  classical
  ext x
  constructor
  · intro hx
    have hxD : ∀ i, dlo i < x i ∧ x i < dhi i := by
      simpa [PParabolic.Analysis.Comparison.spatialBox] using hx.1
    have hxC : ¬ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
      intro h
      apply hx.2
      change ∀ i ∈ Set.univ, x i ∈ Set.Icc (lo i) (hi i)
      simpa only [mem_univ, true_implies, mem_Icc] using h
    obtain ⟨i, hiOut⟩ := not_forall.mp hxC
    rcases not_and_or.mp hiOut with hleft | hright
    · apply mem_iUnion.mpr ⟨(i,true), ?_⟩
      change ∀ k, (if k = i then if true then dlo k else hi k else dlo k) < x k ∧
        x k < (if k = i then if true then lo k else dhi k else dhi k)
      intro k
      by_cases hk : k = i
      · subst k
        simpa using ⟨(hxD i).1, not_le.mp hleft⟩
      · simpa [hk] using hxD k
    · apply mem_iUnion.mpr ⟨(i,false), ?_⟩
      change ∀ k, (if k = i then if false then dlo k else hi k else dlo k) < x k ∧
        x k < (if k = i then if false then lo k else dhi k else dhi k)
      intro k
      by_cases hk : k = i
      · subst k
        simpa using ⟨not_le.mp hright, (hxD i).2⟩
      · simpa [hk] using hxD k
  · intro hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    rcases j with ⟨i,b⟩
    have hj' : ∀ k,
        (if k = i then if b then dlo k else hi k else dlo k) < x k ∧
        x k < (if k = i then if b then lo k else dhi k else dhi k) := by
      simpa [PParabolic.Analysis.Comparison.spatialBox] using hj
    have hxD : ∀ k, dlo k < x k ∧ x k < dhi k := by
      intro k
      by_cases hk : k = i
      · subst k
        cases b with
        | false =>
            have hji := hj' i
            simp at hji
            exact ⟨(hcompact i).1.trans ((hCint i).trans hji.1), hji.2⟩
        | true =>
            have hji := hj' i
            simp at hji
            exact ⟨hji.1, hji.2.trans ((hCint i).trans (hcompact i).2)⟩
      · simpa [hk] using hj k
    have hxnotC : x ∉ Set.pi Set.univ
        (fun k : Fin n => Set.Icc (lo k) (hi k)) := by
      intro hxc
      have hxc' : ∀ k, lo k ≤ x k ∧ x k ≤ hi k := by
        change ∀ k ∈ Set.univ, x k ∈ Set.Icc (lo k) (hi k) at hxc
        simpa only [mem_univ, true_implies, mem_Icc] using hxc
      cases b with
      | false =>
          have hji := hj' i
          simp at hji
          exact (not_lt_of_ge (hxc' i).2) hji.1
      | true =>
          have hji := hj' i
          simp at hji
          exact (not_lt_of_ge (hxc' i).1) hji.2
    exact ⟨hxD,hxnotC⟩

private theorem box_contact_step1_annular_solution_from_cutoff {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp : ℝ) (_hR : 0 < R) (_hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
    ∃ dlo dhi : PParabolic.Space n, ∃ w : PParabolic.Space n × ℝ → ℝ,
      (∀ i j, dhi i - dlo i = dhi j - dlo j) ∧
      (∀ i, dlo i < dhi i) ∧
      (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R ∧
      IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
      IsConnected (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
      Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
      PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
      ContinuousOn w
        (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1)) ∧
      PParabolic.IsWeakSolution p
        ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Ioo s (T+1)) w ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), w (x,s) = 0) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∈ C →
        ∀ t (ht : t ∈ Set.Icc s (T+1)), w (x,t) = amp * cutoff ⟨t,ht⟩) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∉ C →
        ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1)) →
        PParabolic.IsWeakSolution p
          ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Ioo s (T+1)) v →
        (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), v (x,s) = 0) →
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∈ C →
          ∀ t (ht : t ∈ Set.Icc s (T+1)), v (x,t) = amp * cutoff ⟨t,ht⟩) →
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∉ C →
          ∀ t ∈ Set.Icc s (T+1), v (x,t) = 0) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1), v z = w z) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1),
        0 ≤ w z ∧ w z ≤ amp) ∧
      PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C =
        ⋃ j : Fin n × Bool,
          PParabolic.Analysis.Comparison.spatialBox
            (fun k => if k = j.1 then if j.2 then dlo k else hi k else dlo k)
            (fun k => if k = j.1 then if j.2 then lo k else dhi k else dhi k) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  have hCint : ∀ i, lo i < hi i := by
    rcases hCInterior with ⟨x,hxinterior⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hxinterior)
    have hxC : x ∈ C := interior_subset hxinterior
    intro i
    let y : PParabolic.Space n := Function.update x i (x i-δ/2)
    have hycoord (j : Fin n) : dist (x j) (y j) < δ := by
      by_cases hji : j = i
      · subst j
        simp only [y, Function.update_self, Real.dist_eq]
        have hpos : 0 < δ/2 := by linarith
        rw [show x i-(x i-δ/2)=δ/2 by ring,abs_of_pos hpos]
        linarith
      · have hyj : y j = x j := by simp [y,hji]
        rw [hyj]
        exact (dist_self _).trans_lt hδ
    have hdist : dist x y < δ := by
      rw [dist_pi_lt_iff hδ]
      exact hycoord
    have hyC := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hyi : y i = x i-δ/2 := by simp [y]
    have hylo := (hyC i (mem_univ i)).1
    rw [hyi] at hylo
    have hxhi := (hxC i (mem_univ i)).2
    linarith
  have hCweak : ∀ i, lo i ≤ hi i := fun i => (hCint i).le
  obtain ⟨dlo,dhi,δ,hδ,hcoords,hD1,hcompact,hD1cube,hD1ball⟩ :=
    boxContactL_exists_outer_cube_source R lo hi hCint hCube hCball
  have hCcompact : ∀ i, dlo i < lo i ∧ hi i < dhi i := hcompact
  let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
  have hCeq : PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox lo hi = C := by
    ext x
    change (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ↔
      (∀ i ∈ Set.univ, x i ∈ Set.Icc (lo i) (hi i))
    simp only [mem_univ, true_implies, mem_Icc]
  have hGeq : PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus dlo dhi lo hi = G := by
    change (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox lo hi) = _
    rw [hCeq]
  have hGopen : IsOpen G := by
    have hDopen : IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
    have hCclosed : IsClosed C := by
      dsimp [C]
      exact isClosed_set_pi (fun i _ => isClosed_Icc)
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi ∩ Cᶜ)
    exact hDopen.inter hCclosed.isOpen_compl
  have hGconnected : IsConnected G := by
    rw [← hGeq]
    exact PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isConnected hn dlo dhi lo hi hD1 hCint hCcompact
  have hGbounded : Bornology.IsBounded G := by
    rw [← hGeq]
    exact PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded dlo dhi lo hi
  have hGlip : PParabolic.Analysis.HasLipschitzBoundary G := by
    rw [← hGeq]
    exact PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn dlo dhi lo hi hD1 hCint hCcompact
  obtain ⟨w,hwcont,hwWeak,hWbottom,hWinner,hWouter,hWuniq,hWbound⟩ :=
    boxContact_annular_E1_source_for_cutoff hn p hp dlo dhi lo hi hD1 hCweak
      hCint hCcompact s T amp τ hsτ hτT hamp cutoff hcutoffCont
      hcutoffMono hcutoffS hcutoffOne
  refine ⟨dlo,dhi,w,hD1cube,hD1,hCcompact,hD1ball,hGopen,hGconnected,
    hGbounded,hGlip,hwcont,hwWeak,hWbottom,hWinner,hWouter,hWuniq,
    ⟨hWbound, ?_⟩⟩
  have hslabs := boxContact_rectangularAnnulus_finite_coordinate_union
    dlo dhi lo hi hCint hCcompact
  exact hslabs

private theorem boxContactLSuperparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, (he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hc hp hb z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

private theorem boxContactL_annular_superparabolic_source {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u)
    (hcont : ∀ z ∈ U, ContinuousAt u z) :
    PParabolic.IsSubparabolic p U (fun z => (u z : EReal)) := by
  have hnegWeak : PParabolic.IsWeakSupersolution p U (fun z => -u z) := by
    obtain ⟨g, hg⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw hu
    exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
      (fun z => -u z)).mpr ⟨g, hg⟩
  have hLowerNeg : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ -u y := by
    intro z hz
    have hAt : ContinuousAt (fun y => -u y) z := (hcont z hz).neg
    have hstrict : -u z - 1 < -u z := by nlinarith
    have hnearScalar : Set.Ioi (-u z - 1) ∈ 𝓝 (-u z) :=
      isOpen_Ioi.mem_nhds hstrict
    have hnear : {y | -u z - 1 < -u y} ∈ 𝓝 z := by
      change ∀ᶠ y in 𝓝 z, -u z - 1 < -u y
      exact hAt.eventually hnearScalar
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    let V := Metric.ball z δ
    refine ⟨V, Metric.ball_mem_nhds z hδ, -u z - 1, ?_⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    exact le_of_lt (hball hy)
  obtain ⟨uNeg, huNeg, hNegSuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU (fun z => -u z)
      hnegWeak hLowerNeg
  have hNegEq : EqOn uNeg (fun z => -(u z : EReal)) U := by
    intro z hz
    rw [huNeg ⟨z, hz⟩]
    have hAt : ContinuousAt (fun y => -u y) z := (hcont z hz).neg
    simpa using PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU (fun y => -u y) ⟨z, hz⟩ hAt
  change PParabolic.IsSuperparabolic p U (fun z => -(u z : EReal))
  exact boxContactLSuperparabolic_congr_on hNegSuper hNegEq

private theorem boxContactLSuperparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz


private theorem boxContact_annular_majorant_comparison_for_cutoff {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp τ : ℝ) (_hR : 0 < R) (_hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1)
    (dlo dhi clo chi : PParabolic.Space n)
    (_hD1 : ∀ i, dlo i < dhi i)
    (_hC : ∀ i, clo i ≤ chi i)
    (_hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ Set.Icc s (T+1)))
    (hwWeak : PParabolic.IsWeakSolution p
      ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ
        Set.Ioo s (T+1)) w)
    (hWbottom : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))), w (x,s) = 0)
    (hWinner : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t (ht : t ∈ Set.Icc s (T+1)), w (x,t) = amp * cutoff ⟨t, ht⟩)
    (hWouter : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∉ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ G ×ˢ Set.Ioo s T,
      (w z : EReal) ≤ v z := by
  classical
  have hcutoffRange (t : Set.Icc s (T+1)) : 0 ≤ cutoff t ∧ cutoff t ≤ 1 := by
    have hleft : (⟨s, ⟨le_rfl, by linarith⟩⟩ : Set.Icc s (T+1)) ≤ t :=
      Subtype.mk_le_mk.mpr t.property.1
    have hright : t ≤ (⟨T+1, ⟨by linarith, le_rfl⟩⟩ : Set.Icc s (T+1)) :=
      Subtype.mk_le_mk.mpr t.property.2
    have hlo := hcutoffMono hleft
    have hhi := hcutoffMono hright
    have hone := hcutoffOne ⟨T+1, ⟨by linarith, le_rfl⟩⟩ (by linarith)
    rw [hcutoffS] at hlo
    rw [hone] at hhi
    exact ⟨hlo, hhi⟩
  intro Q C G ψ
  let U : Set (PParabolic.Space n × ℝ) := G ×ˢ Set.Ioo s (T+1)
  let K : Set (PParabolic.Space n × ℝ) := closure G ×ˢ Set.Icc s (T+1)
  have hD1open : IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hGsubD1 : G ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := fun _ hz => hz.1
  have hclosureG : closure G ⊆ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := closure_mono hGsubD1
  have hD1compact : IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi
  have hGcompact : IsCompact (closure G) :=
    hD1compact.of_isClosed_subset isClosed_closure hclosureG
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hUsubK : U ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx, ht⟩
    exact ⟨subset_closure hx, ht.1.le, ht.2.le⟩
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hGopen.prod isOpen_Ioo
  have hUbounded : Bornology.IsBounded U := hKcompact.isBounded.subset hUsubK
  have hUQ : U ⊆ Q := by
    intro z hz
    apply hD1Q
    exact ⟨hclosureG (subset_closure hz.1), ⟨hz.2.1.le, (hz.2.2).le⟩⟩
  have hKQ : K ⊆ Q := by
    intro z hz
    exact hD1Q ⟨hclosureG hz.1, hz.2⟩
  have hclosureU : closure U = K := by
    dsimp [U,K]
    rw [closure_prod_eq, closure_Ioo (by linarith : s < T+1).ne]
  have hWcontK : ContinuousOn w K := by
    dsimp [K,G,C]
    exact hwcont
  have hWusc : UpperSemicontinuousOn (fun z => (w z : EReal)) K :=
    (continuous_coe_real_ereal.comp_continuousOn hWcontK).upperSemicontinuousOn
  have hWsub : PParabolic.IsSubparabolic p U (fun z => (w z : EReal)) :=
    boxContactL_annular_superparabolic_source hn hUopen w hwWeak (fun z hz => by
      exact (hwcont z (hUsubK hz)).continuousAt
        (mem_of_superset (hUopen.mem_nhds hz) hUsubK))
  have hshiftCompare : ∀ ε : ℝ, 0 < ε →
      ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ U, z.2 < T →
        (w z : EReal) ≤ v z + (ε : EReal) := by
    intro ε hε v hv z hz hzt
    let vε : PParabolic.Space n × ℝ → EReal := fun y => v y + (ε : EReal)
    have hvε : PParabolic.IsSuperparabolic p Q vε :=
      PParabolic.Capacity.Internal.Necessity.superparabolic_add_constant_source hv.1
    have hvεU : PParabolic.IsSuperparabolic p U vε :=
      boxContactLSuperparabolic_restrict_open hvε hUopen hUQ
    have hVls : LowerSemicontinuousOn vε Q := hvε.1
    have hbd : ∀ ζ ∈ frontier U, ζ.2 < T →
        ⊥ < Filter.liminf vε (𝓝[U] ζ) ∧
        Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) < ⊤ ∧
        Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) ≤ Filter.liminf vε (𝓝[U] ζ) := by
      intro ζ hζ hζT
      rw [hUopen.frontier_eq] at hζ
      have hζK : ζ ∈ K := by rw [← hclosureU]; exact hζ.1
      have hζQ : ζ ∈ Q := hKQ hζK
      have htime : s ≤ ζ.2 ∧ ζ.2 ≤ T+1 := hζK.2
      have hVnonneg : (0 : EReal) ≤ v ζ := (hv.2 ζ hζQ).1
      have hVpositive : (ε : EReal) ≤ vε ζ := by
        dsimp [vε]
        exact le_add_of_nonneg_left hVnonneg
      have hVlim : vε ζ ≤ Filter.liminf vε (𝓝[U] ζ) := by
        exact lowerSemicontinuousWithinAt_iff_le_liminf.mp
          ((hVls ζ hζQ).mono hUQ)
      have hPos : ⊥ < Filter.liminf vε (𝓝[U] ζ) :=
        (EReal.bot_lt_coe ε).trans_le (hVpositive.trans hVlim)
      have hWlim : Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) ≤
          (w ζ : EReal) := by
        exact upperSemicontinuousWithinAt_iff_limsup_le.mp
          ((hWusc ζ hζK).mono hUsubK)
      have hWfinite : Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) < ⊤ :=
        hWlim.trans_lt (EReal.coe_lt_top (w ζ))
      have hWboundary : (w ζ : EReal) ≤ vε ζ := by
        by_cases hbottom : ζ.2 = s
        · have hw0 := hWbottom ζ.1 hζK.1
          have hζeq : ζ = (ζ.1, s) := Prod.ext rfl hbottom
          rw [hζeq] at hVnonneg ⊢
          rw [hw0]
          dsimp [vε]
          have hEps : (0 : EReal) ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hε.le
          exact add_nonneg hVnonneg hEps
        · have hstime : s < ζ.2 := lt_of_le_of_ne htime.1 (Ne.symm hbottom)
          have htimeTop : ζ.2 < T+1 := by linarith
          have hnotU : ζ.1 ∉ G := by
            intro hx
            apply hζ.2
            exact ⟨hx, ⟨hstime, htimeTop⟩⟩
          have hxfront : ζ.1 ∈ frontier G := by
            rw [hGopen.frontier_eq]
            exact ⟨hζK.1, hnotU⟩
          by_cases hxC : ζ.1 ∈ C
          · have hwinner := hWinner ζ.1 hxfront hxC ζ.2 ⟨htime.1, htime.2⟩
            rw [hwinner]
            have hχ := hcutoffRange ⟨ζ.2, htime⟩
            have hmul : amp * cutoff ⟨ζ.2, htime⟩ ≤ amp := by
              calc
                amp * cutoff ⟨ζ.2, htime⟩ ≤ amp * 1 :=
                  mul_le_mul_of_nonneg_left hχ.2 hamp.le
                _ = amp := mul_one _
            have hψ : (amp : EReal) ≤ v ζ := by
              have hmem : ζ ∈ C ×ˢ Set.Icc s T := ⟨hxC, ⟨htime.1, hζT.le⟩⟩
              have hmajor := (hv.2 ζ hζQ).2
              have hψval : ψ ζ = amp := by
                dsimp [ψ]
                simp [hmem]
              rw [hψval] at hmajor
              exact hmajor
            have hEps : (0 : EReal) ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hε.le
            have hvEps : v ζ ≤ v ζ + (ε : EReal) := le_add_of_nonneg_right hEps
            exact (EReal.coe_le_coe_iff.mpr hmul).trans (hψ.trans hvEps)
          · have hwouter := hWouter ζ.1 hxfront hxC ζ.2 ⟨htime.1, htime.2⟩
            rw [hwouter]
            dsimp [vε]
            have hEps : (0 : EReal) ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hε.le
            have hvEps : v ζ ≤ v ζ + (ε : EReal) := le_add_of_nonneg_right hEps
            exact hVnonneg.trans hvEps
      exact ⟨hPos, hWfinite, (hWlim.trans hWboundary).trans hVlim⟩
    have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp U hUopen
      hUbounded vε (fun y => (w y : EReal)) hvεU hWsub T hbd z hz hzt
    simpa [vε] using hcmp
  intro v hv z hz
  have hzU : z ∈ U := ⟨hz.1, ⟨hz.2.1, lt_trans hz.2.2 (by linarith)⟩⟩
  have hzT : z.2 < T := hz.2.2
  by_cases hvtop : v z = ⊤
  · simp [hvtop]
  · have hvbot : v z ≠ ⊥ := hv.1.2.1 z (hUQ hzU)
    have hcoeV : ((v z).toReal : EReal) = v z := EReal.coe_toReal hvtop hvbot
    have hreal : w z ≤ (v z).toReal := by
      by_contra hnot
      have hgap : 0 < w z - (v z).toReal := sub_pos.mpr (lt_of_not_ge hnot)
      let ε : ℝ := (w z - (v z).toReal)/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hcmp := hshiftCompare ε hε v hv z hzU hzT
      have hcast : (w z : EReal) ≤ (((v z).toReal + ε : ℝ) : EReal) := by
        calc
          (w z : EReal) ≤ v z + (ε : EReal) := hcmp
          _ = (((v z).toReal + ε : ℝ) : EReal) := by
            calc
              v z + (ε : EReal) = ((v z).toReal : EReal) + (ε : EReal) :=
                congrArg (fun x : EReal => x + (ε : EReal)) hcoeV.symm
              _ = (((v z).toReal + ε : ℝ) : EReal) := by rw [← EReal.coe_add]
      have hreal' := EReal.coe_le_coe_iff.mp hcast
      dsimp [ε] at hreal'
      linarith
    rw [← hcoeV]
    exact EReal.coe_le_coe_iff.mpr hreal

private theorem boxContactL_box_lowerFace_not_interior {n : ℕ} (lo hi x : PParabolic.Space n) (i : Fin n)
    (hxi : x i = lo i) :
    x ∉ interior (Set.pi Set.univ (fun j : Fin n => Set.Icc (lo j) (hi j))) := by
  intro hxint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hxint)
  let y : PParabolic.Space n := Function.update x i (x i - δ/2)
  have hycoord (j : Fin n) : dist (x j) (y j) < δ := by
    by_cases hji : j = i
    · subst j
      simp only [y, Function.update_self, Real.dist_eq]
      have hpos : 0 < δ/2 := by linarith
      rw [show x i - (x i - δ/2) = δ/2 by ring, abs_of_pos hpos]
      linarith
    · have hyj : y j = x j := by simp [y, hji]
      rw [hyj]
      exact (dist_self _).trans_lt hδ
  have hdist : dist x y < δ := by
    rw [dist_pi_lt_iff hδ]
    exact hycoord
  have hmem : y ∈ Metric.ball x δ := by
    change dist y x < δ
    simpa [dist_comm] using hdist
  have hyC := hball hmem
  have hyi : y i = x i - δ/2 := by simp [y]
  have hlowC := (hyC i (mem_univ i)).1
  rw [hyi, hxi] at hlowC
  linarith

private theorem boxContactL_box_upperFace_not_interior {n : ℕ} (lo hi x : PParabolic.Space n) (i : Fin n)
    (hxi : x i = hi i) :
    x ∉ interior (Set.pi Set.univ (fun j : Fin n => Set.Icc (lo j) (hi j))) := by
  intro hxint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hxint)
  let y : PParabolic.Space n := Function.update x i (x i + δ/2)
  have hycoord (j : Fin n) : dist (x j) (y j) < δ := by
    by_cases hji : j = i
    · subst j
      simp only [y, Function.update_self, Real.dist_eq]
      have hpos : 0 < δ/2 := by linarith
      rw [show x i - (x i + δ/2) = -(δ/2) by ring, abs_neg, abs_of_pos hpos]
      linarith
    · have hyj : y j = x j := by simp [y, hji]
      rw [hyj]
      exact (dist_self _).trans_lt hδ
  have hdist : dist x y < δ := by
    rw [dist_pi_lt_iff hδ]
    exact hycoord
  have hmem : y ∈ Metric.ball x δ := by
    change dist y x < δ
    simpa [dist_comm] using hdist
  have hyC := hball hmem
  have hyi : y i = x i + δ/2 := by simp [y]
  have hhighC := (hyC i (mem_univ i)).2
  rw [hyi, hxi] at hhighC
  linarith

private theorem boxContactL_boxFace_not_interior {n : ℕ} (lo hi x : PParabolic.Space n) (i : Fin n)
    (hface : x i = lo i ∨ x i = hi i) :
    x ∉ interior (Set.pi Set.univ (fun j : Fin n => Set.Icc (lo j) (hi j))) := by
  rcases hface with hlow | hhigh
  · exact boxContactL_box_lowerFace_not_interior lo hi x i hlow
  · exact boxContactL_box_upperFace_not_interior lo hi x i hhigh

private theorem boxContactL_frontierG_of_box_boundary {n : ℕ}
    (lo hi clo chi x : PParabolic.Space n)
    (_hbox : ∀ i, lo i < hi i)
    (hinner : ∀ i, lo i < clo i ∧ chi i < hi i)
    (hxC : x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)))
    (hxnotInt : x ∉ interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i)))) :
    x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))) := by
  let D1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))
  let G : Set (PParabolic.Space n) := D1 \ C
  have hDopen : IsOpen D1 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hDopen.inter hCclosed.isOpen_compl
  have hxD : x ∈ D1 := by
    change ∀ i, lo i < x i ∧ x i < hi i
    intro i
    have hxi := hxC i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hinner i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hinner i).2⟩
  have hxnotG : x ∉ G := by
    intro hx
    exact hx.2 hxC
  have hxclG : x ∈ closure G := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
    have hWopen : IsOpen (Metric.ball x r ∩ D1) := Metric.isOpen_ball.inter hDopen
    have hxW : x ∈ Metric.ball x r ∩ D1 := ⟨Metric.mem_ball_self hr, hxD⟩
    by_contra hnone
    have hsubset : Metric.ball x r ∩ D1 ⊆ C := by
      intro y hy
      by_contra hyC
      apply hnone
      exact ⟨y, hballV hy.1, ⟨hy.2, hyC⟩⟩
    have hWnhds : Metric.ball x r ∩ D1 ∈ 𝓝 x := hWopen.mem_nhds hxW
    have hxWInterior : x ∈ interior (Metric.ball x r ∩ D1) :=
      mem_interior_iff_mem_nhds.mpr hWnhds
    have hxInterior : x ∈ interior C := interior_mono hsubset hxWInterior
    exact hxnotInt hxInterior
  rw [hGopen.frontier_eq]
  exact ⟨hxclG, hxnotG⟩

private theorem boxContactL_annular_solution_uniform_lower_collar {n : ℕ}
    (hn : 2 ≤ n) (lo hi dlo dhi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (hCint : ∀ i, lo i < hi i)
    (hcompact : ∀ i, dlo i < lo i ∧ hi i < dhi i)
    (s τ T amp ε : ℝ) (hsτ : s < τ) (hτT : τ < T)
    (_hamp : 0 < amp) (hε : 0 < ε)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
        (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Set.Icc s (T+1)))
    (hWinner : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
        (fun i : Fin n => Set.Icc (lo i) (hi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) →
      ∀ t (ht : t ∈ Set.Icc s (T+1)), w (x,t) = amp * cutoff ⟨t,ht⟩) :
    ∃ N : Set (PParabolic.Space n), IsOpen N ∧
      Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆ N ∧
      N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      closure N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      ∃ δ : ℝ, 0 < δ ∧
        N = PParabolic.Analysis.Comparison.spatialBox (fun i => lo i-δ/2) (fun i => hi i+δ/2) ∩
          PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      ∃ σ : ℝ, 0 < σ ∧
        τ < T-σ ∧
        ∀ x ∈ N \ Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)),
          ∀ t ∈ Set.Ico (T-σ) T, amp-ε/4 ≤ w (x,t) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let D1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi
  let G : Set (PParabolic.Space n) := D1 \ C
  let K : Set (PParabolic.Space n × ℝ) := closure G ×ˢ Set.Icc s (T+1)
  have hD1open : IsOpen D1 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hGsubD1 : G ⊆ D1 := fun _ hx => hx.1
  have hclosureG : closure G ⊆ closure D1 := closure_mono hGsubD1
  have hD1compact : IsCompact (closure D1) := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi
  have hGcompact : IsCompact (closure G) :=
    hD1compact.of_isClosed_subset isClosed_closure hclosureG
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hWcontK : ContinuousOn w K := by
    dsimp [K,G,C,D1]
    exact hwcont
  have hUC : UniformContinuousOn w K :=
    hKcompact.uniformContinuousOn_of_continuous hWcontK
  obtain ⟨δ₀, hδ₀, hδw⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/4) (by linarith)
  let gap : Fin n → ℝ := fun i => min (lo i-dlo i) (dhi i-hi i)
  have hgapPos : ∀ i, 0 < gap i := by
    intro i
    dsimp [gap]
    exact lt_min (by linarith [(hcompact i).1]) (by linarith [(hcompact i).2])
  have hnPos : 0 < n := by omega
  have hFin : Nonempty (Fin n) := ⟨⟨0, hnPos⟩⟩
  obtain ⟨i₀, _hi₀, hmin⟩ :=
    Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
  let γ : ℝ := gap i₀
  have hγ : 0 < γ := hgapPos i₀
  have hγbound (i : Fin n) : γ ≤ gap i := by
    dsimp [γ]
    exact hmin i (Finset.mem_univ i)
  let δ : ℝ := min δ₀ γ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₀bound : δ ≤ δ₀ := min_le_left _ _
  have hδγbound : δ ≤ γ := min_le_right _ _
  have hδcoordlo (i : Fin n) : δ ≤ lo i-dlo i :=
    (hδγbound.trans (hγbound i)).trans (min_le_left _ _)
  have hδcoordhi (i : Fin n) : δ ≤ dhi i-hi i :=
    (hδγbound.trans (hγbound i)).trans (min_le_right _ _)
  let N : Set (PParabolic.Space n) :=
    PParabolic.Analysis.Comparison.spatialBox (fun i => lo i-δ/2) (fun i => hi i+δ/2) ∩ D1
  have hNopen : IsOpen N := by
    dsimp [N]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).inter hD1open
  have hCN : C ⊆ N := by
    intro x hx
    have hxpi : ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
      intro i
      have hxi := hx i (mem_univ i)
      exact ⟨hxi.1, hxi.2⟩
    refine ⟨?_, ?_⟩
    · intro i
      constructor <;> dsimp <;> linarith [(hxpi i).1, (hxpi i).2, hδ]
    · intro i
      constructor
      · exact lt_of_lt_of_le (hcompact i).1 (hxpi i).1
      · exact lt_of_le_of_lt (hxpi i).2 (hcompact i).2
  have hNsub : N ⊆ D1 := fun _ hx => hx.2
  have hNclosureSub : closure N ⊆ D1 := by
    intro x hx
    have hNbox : N ⊆ PParabolic.Analysis.Comparison.spatialBox
        (fun i => lo i-δ/2) (fun i => hi i+δ/2) := inter_subset_left
    have hxcoord := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
      (fun i => lo i-δ/2) (fun i => hi i+δ/2) (closure_mono hNbox hx)
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    constructor
    · exact (by nlinarith [(hxcoord i).1, hδcoordlo i])
    · exact (by nlinarith [(hxcoord i).2, hδcoordhi i])
  let σ : ℝ := (T-τ)/2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hτbefore : τ < T-σ := by dsimp [σ]; linarith
  have hWlower (x : PParabolic.Space n) (hxN : x ∈ N \ C)
      (t : ℝ) (ht : t ∈ Set.Ico (T-σ) T) : amp-ε/4 ≤ w (x,t) := by
    have hxN' : x ∈ N := hxN.1
    have hxnotC : x ∉ C := hxN.2
    have hxExp : x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i-δ/2) (fun i => hi i+δ/2) := hxN'.1
    have hxD1 : x ∈ D1 := hxN'.2
    let xproj : PParabolic.Space n := fun i => max (lo i) (min (hi i) (x i))
    have hxprojC : xproj ∈ C := by
      change ∀ i ∈ Set.univ, xproj i ∈ Set.Icc (lo i) (hi i)
      intro i hmem
      have hxcoord : xproj i ∈ Set.Icc (lo i) (hi i) := by
        dsimp [xproj]
        exact ⟨le_max_left _ _, max_le (hCint i).le (min_le_left _ _)⟩
      exact hxcoord
    have hxnotC' : ¬ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
      intro hx
      apply hxnotC
      change ∀ i ∈ Set.univ, x i ∈ Set.Icc (lo i) (hi i)
      intro i hmem
      exact ⟨(hx i).1, (hx i).2⟩
    obtain ⟨i, hiNot⟩ := not_forall.mp hxnotC'
    have hviol : x i < lo i ∨ hi i < x i := by
      rcases not_and_or.mp hiNot with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hprojFace : xproj i = lo i ∨ xproj i = hi i := by
      rcases hviol with hlow | hhigh
      · left
        dsimp [xproj]
        rw [min_eq_right (le_of_lt (lt_of_lt_of_le hlow (hCint i).le)),
          max_eq_left (le_of_lt hlow)]
      · right
        dsimp [xproj]
        rw [min_eq_left (le_of_lt hhigh), max_eq_right (hCint i).le]
    have hxprojNotInt : xproj ∉ interior C := by
      exact boxContactL_boxFace_not_interior lo hi xproj i hprojFace
    have hxprojFrontier : xproj ∈ frontier G := by
      apply boxContactL_frontierG_of_box_boundary dlo dhi lo hi xproj hD1
      · exact hcompact
      · exact hxprojC
      · exact hxprojNotInt
    have hxcoord (j : Fin n) : dist (x j) (xproj j) < δ := by
      have hlowMargin := (hxExp j).1
      have hhighMargin := (hxExp j).2
      by_cases hleft : x j < lo j
      · have hproj : xproj j = lo j := by
          dsimp [xproj]
          rw [min_eq_right (le_of_lt (lt_of_lt_of_le hleft (hCint j).le)),
            max_eq_left (le_of_lt hleft)]
        rw [hproj, Real.dist_eq, abs_of_neg (sub_neg.mpr hleft)]
        dsimp at hlowMargin
        linarith
      · by_cases hright : hi j < x j
        · have hproj : xproj j = hi j := by
            dsimp [xproj]
            rw [min_eq_left (le_of_lt hright), max_eq_right (hCint j).le]
          rw [hproj, Real.dist_eq, abs_of_pos (sub_pos.mpr hright)]
          dsimp at hhighMargin
          linarith
        · have hleft' : lo j ≤ x j := le_of_not_gt hleft
          have hright' : x j ≤ hi j := le_of_not_gt hright
          have hproj : xproj j = x j := by
            dsimp [xproj]
            rw [min_eq_right hright', max_eq_right hleft']
          rw [hproj]
          exact (dist_self _).trans_lt hδ
    have hdistSpace : dist x xproj < δ := by
      rw [dist_pi_lt_iff hδ]
      exact hxcoord
    have htτ : τ < t := lt_of_lt_of_le hτbefore ht.1
    have htIcc : t ∈ Set.Icc s (T+1) := by
      constructor
      · exact le_of_lt (lt_trans hsτ htτ)
      · exact (lt_trans ht.2 (by linarith)).le
    have hxK : (x,t) ∈ K := by
      exact ⟨subset_closure ⟨hxD1,hxnotC⟩, htIcc⟩
    have hxprojK : (xproj,t) ∈ K := by
      exact ⟨frontier_subset_closure hxprojFrontier, htIcc⟩
    have hdistProd : dist (x,t) (xproj,t) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdistSpace hδ
    have htrace : w (xproj,t) = amp := by
      have hwin := hWinner xproj hxprojFrontier hxprojC t htIcc
      have hone := hcutoffOne ⟨t,htIcc⟩ (le_of_lt htτ)
      rw [hone] at hwin
      simpa using hwin
    have herr := hδw (x,t) hxK (xproj,t) hxprojK (hdistProd.trans_le hδ₀bound)
    rw [htrace, Real.dist_eq] at herr
    have habs := abs_lt.mp herr
    linarith
  refine ⟨N,hNopen,hCN,hNsub,hNclosureSub,δ,hδ,?_,σ,hσ,hτbefore,?_⟩
  · rfl
  exact hWlower


private theorem box_contact_preTop_collar_from_arbitrary_cutoff
    {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp) (hε : 0 < ε)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∃ dlo dhi : PParabolic.Space n, ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ N : Set (PParabolic.Space n), ∃ σ : ℝ,
        (∀ i j, dhi i - dlo i = dhi j - dlo j) ∧
        (∀ i, dlo i < dhi i) ∧
        (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
        closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R ∧
        IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
        IsConnected (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
        Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
        PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ∧
        ContinuousOn w (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1)) ∧
        PParabolic.IsWeakSolution p
          ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Ioo s (T+1)) w ∧
        (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), w (x,s) = 0) ∧
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∈ C →
          ∀ t (ht : t ∈ Set.Icc s (T+1)), w (x,t) = amp * cutoff ⟨t,ht⟩) ∧
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∉ C →
          ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) ∧
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1)) →
          PParabolic.IsWeakSolution p
            ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Ioo s (T+1)) v →
          (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), v (x,s) = 0) →
          (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∈ C →
            ∀ t (ht : t ∈ Set.Icc s (T+1)), v (x,t) = amp * cutoff ⟨t,ht⟩) →
          (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∉ C →
            ∀ t ∈ Set.Icc s (T+1), v (x,t) = 0) →
          ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1), v z = w z) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C) ×ˢ Set.Icc s (T+1),
          0 ≤ w z ∧ w z ≤ amp) ∧
        IsOpen N ∧ C ⊆ N ∧ N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
        IsCompact (closure N) ∧ closure N ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
        (∃ δ : ℝ, 0 < δ ∧
          N = PParabolic.Analysis.Comparison.spatialBox (fun i => lo i-δ/2) (fun i => hi i+δ/2) ∩
            PParabolic.Analysis.Comparison.spatialBox dlo dhi) ∧ 0 < σ ∧ τ < T-σ ∧
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∈ C →
          ∀ t ∈ Set.Icc τ T, w (x,t) = amp) ∧
        (∀ x ∈ N \ C, ∀ t ∈ Set.Ico (T-σ) T,
          ((w (x,t) : EReal) ≤ PParabolic.balayage p R b ψ (x,t)) ∧
          ((amp-ε/4 : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
          amp-ε/4 ≤ w (x,t)) ∧
        ∀ x ∈ N, ∀ t ∈ Set.Ico (T-σ) T,
          ((amp-ε/4 : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  have hCint : ∀ i, lo i < hi i := by
    rcases hCInterior with ⟨x, hxinterior⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hxinterior)
    have hxC : x ∈ C := interior_subset hxinterior
    intro i
    let y : PParabolic.Space n := Function.update x i (x i-δ/2)
    have hycoord (j : Fin n) : dist (x j) (y j) < δ := by
      by_cases hji : j = i
      · subst j
        simp only [y, Function.update_self, Real.dist_eq]
        have hpos : 0 < δ/2 := by linarith
        rw [show x i-(x i-δ/2)=δ/2 by ring, abs_of_pos hpos]
        linarith
      · have hyj : y j = x j := by simp [y,hji]
        rw [hyj]
        exact (dist_self _).trans_lt hδ
    have hdist : dist x y < δ := by
      rw [dist_pi_lt_iff hδ]
      exact hycoord
    have hyC := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hyi : y i = x i-δ/2 := by simp [y]
    have hylo := (hyC i (mem_univ i)).1
    rw [hyi] at hylo
    have hxhi := (hxC i (mem_univ i)).2
    linarith
  have hCweak : ∀ i, lo i ≤ hi i := fun i => (hCint i).le
  obtain ⟨dlo,dhi,w,hD1cube,hD1,hcompact,hD1ball,hGopen,hGconnected,
      hGbounded,hGlip,hwcont,hwWeak,hWbottom,hWinner,hWouter,hWuniq,
      ⟨hWbound,_hfiniteUnion⟩⟩ :=
    box_contact_step1_annular_solution_from_cutoff hn p hp R b s τ T amp hR hbs
      hsτ hτT hamp lo hi hCInterior hCube hCball cutoff hcutoffCont
      hcutoffMono hcutoffS hcutoffOne
  have hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    exact ⟨hD1ball hz.1, hbs.trans_le hz.2.1⟩
  have hCweak : ∀ i, lo i ≤ hi i := fun i => (hCint i).le
  obtain ⟨N,hNopen,hCN,hNsub,hNclosureSub,_δ,_hδ,_hNshape,σ,hσ,hτbefore,hWlower⟩ :=
    boxContactL_annular_solution_uniform_lower_collar hn lo hi dlo dhi hD1 hCint hcompact
      s τ T amp ε hsτ hτT hamp hε cutoff hcutoffOne w hwcont hWinner
  let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
  let U : Set (PParabolic.Space n × ℝ) := G ×ˢ Set.Ioo s T
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hUopen : IsOpen U := hGopen.prod isOpen_Ioo
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hUsubQ : U ⊆ Q := by
    intro z hz
    have hzD : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hz.1.1
    exact hD1Q ⟨subset_closure hzD,⟨hz.2.1.le,(lt_trans hz.2.2 (by linarith)).le⟩⟩
  have hcomparison := boxContact_annular_majorant_comparison_for_cutoff
    hn p hp R b s T amp τ hR hbs hsτ hτT hamp cutoff hcutoffMono hcutoffS
      hcutoffOne dlo dhi lo hi hD1 (fun i => hCweak i) hcompact hD1Q
      w hwcont hwWeak hWbottom hWinner hWouter
  have hWcontU : ContinuousOn w U := hwcont.mono (by
    intro z hz
    exact ⟨subset_closure hz.1,⟨hz.2.1.le,(lt_trans hz.2.2 (by linarith)).le⟩⟩)
  let g : PParabolic.Space n × ℝ → EReal := fun z => if z ∈ U then (w z : EReal) else ⊥
  have hgLsc : LowerSemicontinuousOn g Q := by
    intro z hzQ
    by_cases hzU : z ∈ U
    · have hwAt : ContinuousAt (fun y => (w y : EReal)) z :=
        (continuous_coe_real_ereal.comp_continuousOn hWcontU).continuousAt
          (hUopen.mem_nhds hzU)
      apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq
        hwAt.continuousWithinAt.lowerSemicontinuousWithinAt hzQ
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hzU)] with y hy
      simp [g,hy]
    · apply lowerSemicontinuousWithinAt_iff_le_liminf.mpr
      simp [g,hzU]
  have hgRaw : ∀ z ∈ Q, g z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := by
    intro z hzQ
    change g z ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, v.val z
    apply le_iInf
    intro v
    by_cases hzU : z ∈ U
    · have hpoint := hcomparison v v.property z hzU
      simpa [g,hzU] using hpoint
    · simp [g,hzU]
  have hEnv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
  have hgP : ∀ z ∈ Q, g z ≤ PParabolic.balayage p R b ψ z := by
    intro z hzQ
    exact hEnv.2.2 g hgLsc hgRaw z hzQ
  have hside : ∀ x ∈ N \ C, ∀ t ∈ Set.Ico (T-σ) T,
      (amp-ε/4 : ℝ) ≤ w (x,t) := hWlower
  have htrace : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C), x ∈ C →
      ∀ t ∈ Set.Icc τ T, w (x,t) = amp := by
    intro x hxG hxC t ht
    have htdata : t ∈ Set.Icc s (T+1) :=
      ⟨le_trans hsτ.le ht.1, ht.2.trans (by linarith)⟩
    have hwin := hWinner x hxG hxC t htdata
    have hone := hcutoffOne ⟨t,htdata⟩ ht.1
    rw [hone] at hwin
    simpa using hwin
  have hprecontact := PParabolic.Capacity.Internal.Necessity.boxContact_preTop_contact_reuse
    hn p hp R b s T amp hR hbs (lt_trans hsτ hτT) hamp lo hi hCInterior hCball
  have houtside : ∀ x ∈ N \ C, ∀ t ∈ Set.Ico (T-σ) T,
      ((w (x,t) : EReal) ≤ PParabolic.balayage p R b ψ (x,t)) ∧
      ((amp-ε/4 : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) ∧
      amp-ε/4 ≤ w (x,t) := by
    intro x hx t ht
    have hwt := hside x hx t ht
    have hxG : x ∈ G := ⟨hNsub hx.1,hx.2⟩
    have hzU : (x,t) ∈ U := by
      refine ⟨hxG, ?_⟩
      exact ⟨lt_trans hsτ (lt_of_lt_of_le hτbefore ht.1),ht.2⟩
    have hzQ := hUsubQ hzU
    have hP := hgP (x,t) hzQ
    have hge : g (x,t) = (w (x,t) : EReal) := by simp [g,hzU]
    rw [hge] at hP
    have hwtE : ((amp-ε/4 : ℝ) : EReal) ≤ (w (x,t) : EReal) :=
      EReal.coe_le_coe_iff.mpr hwt
    exact ⟨hP,hwtE.trans hP,hwt⟩
  have hfull : ∀ x ∈ N, ∀ t ∈ Set.Ico (T-σ) T,
      ((amp-ε/4 : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t) := by
    intro x hxN t ht
    by_cases hxC : x ∈ C
    · have htIoo : t ∈ Set.Ioo s T :=
        ⟨lt_trans hsτ (lt_of_lt_of_le hτbefore ht.1),ht.2⟩
      have heq := hprecontact (x,t) ⟨hxC,htIoo⟩
      have hreal : amp-ε/4 ≤ amp := by linarith
      rw [heq]
      exact EReal.coe_le_coe_iff.mpr hreal
    · exact (houtside x ⟨hxN,hxC⟩ t ht).2.1
  have hNclosureCompact : IsCompact (closure N) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).of_isClosed_subset
      isClosed_closure (hNclosureSub.trans subset_closure)
  refine ⟨dlo,dhi,w,N,σ,hD1cube,hD1,hcompact,hD1ball,hGopen,hGconnected,
    hGbounded,hGlip,hwcont,hwWeak,hWbottom,hWinner,hWouter,hWuniq,hWbound,
    hNopen,hCN,hNsub,hNclosureCompact,hNclosureSub,
    ⟨_δ,_hδ,_hNshape⟩,hσ,hτbefore,htrace,houtside,hfull⟩


private theorem box_contact_step2_smooth_cutoff_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp) (hε : 0 < ε)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    (amp ≤ ε → ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      ((amp-ε : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ z) ∧
    (ε < amp → ∃ dlo dhi : PParabolic.Space n, ∃ σ : ℝ,
      (∀ i j, dhi i - dlo i = dhi j - dlo j) ∧ 0 < σ ∧
      ∃ Nm : Set (PParabolic.Space n), IsOpen Nm ∧ C ⊆ Nm ∧ Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      IsCompact (closure Nm) ∧ closure Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
        PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      ∃ N0 N1 : Set (PParabolic.Space n), ∃ φ : PParabolic.Space n → ℝ,
      IsOpen N0 ∧ IsOpen N1 ∧ C ⊆ N0 ∧
      IsCompact (closure N0) ∧ closure N0 ⊆ N1 ∧
      IsCompact (closure N1) ∧ closure N1 ⊆ Nm ∧
      Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ N1 ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ amp-ε/2) ∧
      (∀ x ∈ N0, φ x = amp-ε/2) ∧
      ∀ t0 ∈ Set.Ioo (T-σ) T, ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t0)) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  have hCollar := box_contact_preTop_collar_from_arbitrary_cutoff hn p hp
    R b s τ T amp ε hR hbs hsτ hτT hamp hε lo hi hCInterior hCube hCball
    cutoff hcutoffCont hcutoffMono hcutoffS hcutoffOne
  obtain ⟨dlo,dhi,w,Nm,σ,_hD1cube,_hD1,_hcompact,_hD1ball,
      _hGopen,_hGconnected,_hGbounded,_hGlip,_hwcont,_hwWeak,_hWbottom,
      _hWinner,_hWouter,_hWuniq,_hWbound,_hNmopen,_hCN,_hNsub,
      hNmclosureCompact,hNmclosureSub,hNmShape,hσ,hτbefore,_htrace,_houtside,hPcollar⟩ := hCollar
  have hQopen : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hRawNonneg : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      0 ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
    intro z hz
    change (0 : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  have hPnonneg : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      0 ≤ PParabolic.balayage p R b ψ z := by
    intro z hz
    change (0 : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z
    exact (PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope (PParabolic.Analysis.Comparison.continuationCylinder R b)
      hQopen (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ)).2.2
        (fun _ => (0 : EReal)) lowerSemicontinuousOn_const hRawNonneg z hz
  refine ⟨?_, ?_⟩
  · intro hεa z hz
    have hgap : amp-ε ≤ 0 := by linarith
    exact EReal.coe_le_coe_iff.mpr hgap |>.trans (hPnonneg z hz)
  · intro hεa
    obtain ⟨δ,hδ,hNmEq⟩ := hNmShape
    let gap : Fin n → ℝ := fun i => min (lo i-dlo i) (dhi i-hi i)
    have hgapPos : ∀ i, 0 < gap i := by
      intro i
      dsimp [gap]
      exact lt_min (by linarith [_hcompact i]) (by linarith [_hcompact i])
    have hnPos : 0 < n := by omega
    have hFin : Nonempty (Fin n) := ⟨⟨0, hnPos⟩⟩
    obtain ⟨i0,_hi0,hmin⟩ :=
      Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
    let γ : ℝ := gap i0
    have hγ : 0 < γ := hgapPos i0
    have hγbound (i : Fin n) : γ ≤ gap i := by
      dsimp [γ]
      exact hmin i (Finset.mem_univ i)
    let r : ℝ := min (δ/8) (γ/8)
    have hr : 0 < r := by dsimp [r]; positivity
    have hrδ : r ≤ δ/8 := min_le_left _ _
    have hrγ : r ≤ γ/8 := min_le_right _ _
    have h2rδ : 2*r < δ/2 := by nlinarith
    have h2rγ : 2*r < γ := by nlinarith
    let N0 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (fun i => lo i-r) (fun i => hi i+r)
    let N1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (fun i => lo i-2*r) (fun i => hi i+2*r)
    have hN0open : IsOpen N0 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _
    have hN1open : IsOpen N1 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _
    have hCN0 : C ⊆ N0 := by
      intro x hx i
      have hxi := hx i (mem_univ i)
      constructor <;> dsimp [N0] <;> dsimp at * <;> linarith [hxi.1,hxi.2,hr]
    have hN0closure : IsCompact (closure N0) :=
      PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact _ _
    have hN1closure : IsCompact (closure N1) :=
      PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact _ _
    have hN0N1 : closure N0 ⊆ N1 := by
      intro x hx i
      have hxi := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds _ _ hx i
      constructor <;> dsimp [N1] <;> dsimp at * <;> nlinarith [hxi.1,hxi.2,hr]
    have hN1Nm : closure N1 ⊆ Nm := by
      intro x hx
      rw [hNmEq]
      constructor
      · intro i
        have hxi := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds _ _ hx i
        constructor
        · have hbound : γ ≤ lo i-dlo i := (hγbound i).trans (min_le_left _ _)
          nlinarith [hxi.1,h2rγ,hbound]
        · have hbound : γ ≤ dhi i-hi i := (hγbound i).trans (min_le_right _ _)
          nlinarith [hxi.2,h2rγ,hbound]
      · intro i
        have hxi := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds _ _ hx i
        have hboundlo : γ ≤ lo i-dlo i :=
          (hγbound i).trans (min_le_left _ _)
        have hboundhi : γ ≤ dhi i-hi i :=
          (hγbound i).trans (min_le_right _ _)
        constructor <;> nlinarith [hxi.1,hxi.2,h2rγ,hboundlo,hboundhi]
    obtain ⟨χ,hχ,hχcompact,hχN1,hχ01,hχone⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hN0closure hN1open hN0N1
    let φ : PParabolic.Space n → ℝ := fun x => χ x * (amp-ε/2)
    have hφcont : ContDiff ℝ (⊤ : ℕ∞) φ := by
      dsimp [φ]
      exact hχ.mul contDiff_const
    have hφcompact : HasCompactSupport φ := by
      dsimp [φ]
      exact hχcompact.mul_right
    have hφsupport : tsupport φ ⊆ N1 := by
      dsimp [φ]
      exact tsupport_mul_subset_left.trans hχN1
    have hφrange (x : PParabolic.Space n) : 0 ≤ φ x ∧ φ x ≤ amp-ε/2 := by
      have hx := hχ01 x
      have hscale : 0 ≤ amp-ε/2 := by linarith
      dsimp [φ]
      constructor
      · exact mul_nonneg hx.1 hscale
      · calc
          χ x*(amp-ε/2) ≤ 1*(amp-ε/2) :=
            mul_le_mul_of_nonneg_right hx.2 hscale
          _ = amp-ε/2 := one_mul _
    have hφone (x : PParabolic.Space n) (hx : x ∈ N0) : φ x = amp-ε/2 := by
      have hxK : x ∈ closure N0 := subset_closure hx
      have hone := hχone.self_of_nhdsSet x hxK
      simp [φ,hone]
    have hN1Nm' : N1 ⊆ Nm := fun _ hx => hN1Nm (subset_closure hx)
    have hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
        PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro z hz
      exact ⟨_hD1ball hz.1,
        lt_of_lt_of_le hbs hz.2.1⟩
    have hphiP : ∀ t0 ∈ Set.Ioo (T-σ) T, ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t0) := by
      intro t0 ht0 x hxD1
      by_cases hxN1 : x ∈ N1
      · have hxNm := hN1Nm' hxN1
        have htIco : t0 ∈ Set.Ico (T-σ) T := ⟨ht0.1.le,ht0.2⟩
        have hP := hPcollar x hxNm t0 htIco
        have hphi : φ x ≤ amp-ε/2 := (hφrange x).2
        have hreal : φ x ≤ amp-ε/4 := by linarith
        exact EReal.coe_le_coe_iff.mpr hreal |>.trans hP
      · have hφzero : φ x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hxSupport
          exact hxN1 (hφsupport hxSupport)
        have hzQ : (x,t0) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := by
          have htime : t0 ∈ Set.Icc s (T+1) := by
            constructor
            · linarith [hsτ,hτbefore,ht0.1]
            · linarith [ht0.2]
          have hxball : x ∈ PParabolic.euclideanBall (n := n) R :=
            _hD1ball hxD1
          have htIoi : b < t0 := by linarith [hbs,hsτ,hτbefore,ht0.1]
          exact ⟨hxball,htIoi⟩
        rw [hφzero]
        exact hPnonneg (x,t0) hzQ
    refine ⟨dlo,dhi,σ,_hD1cube,hσ,Nm,_hNmopen,_hCN,_hNsub,
      hNmclosureCompact,hNmclosureSub,hD1Q,N0,N1,φ,
      hN0open,hN1open,hCN0,hN0closure,hN0N1,
      hN1closure,hN1Nm,_hNsub,hφcont,hφcompact,hφsupport,
      hφrange,hφone,hphiP⟩


private theorem boxContact_q_comparison_helper_from_site_data {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp t0 t1 : ℝ) (_hR : 0 < R) (ht01 : t0 < t1)
    (lo hi : PParabolic.Space n)
    (dlo dhi : PParabolic.Space n) (hD1 : ∀ i, dlo i < dhi i)
    (φ : PParabolic.Space n → ℝ)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 t1 ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hqE1 : ContinuousOn q
        (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 t1) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 t1) q ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc t0 t1, q (x,t) = 0))
    (hφP : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b
        ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ×ˢ
          Set.Icc s T).indicator (fun _ => amp)) (x,t0)) :
    ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 t1,
      ((q z : ℝ) : EReal) ≤ PParabolic.balayage p R b
        ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ×ˢ
          Set.Icc s T).indicator (fun _ => amp)) z := by
  classical
  rcases hqE1 with ⟨hqcont,hqWeak,hqbottom,hqlateral⟩
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 t1
  let K : Set (PParabolic.Space n × ℝ) := closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 t1
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hUopen : IsOpen U := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi).prod isOpen_Ioo
  have hUsubK : U ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx,ht.1.le,ht.2.le⟩
  have hKQ : K ⊆ Q := hD1Q
  have hPbelowV (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ Q) : PParabolic.balayage p R b ψ z ≤ v.val z := by
    have hEnv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
    have hraw : PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z ≤ v.val z := by
      change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, w.val z) ≤ v.val z
      exact iInf_le_of_le ⟨v.val,v.property⟩ le_rfl
    change PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z ≤ v.val z
    exact (hEnv.2.1 z hz).trans hraw
  have hqPara : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox dlo dhi t0 t1) q := by
    change ContinuousOn q (PParabolic.Analysis.Comparison.comparisonBox dlo dhi t0 t1) ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox dlo dhi t0 t1) q
    constructor
    · have hboxU : PParabolic.Analysis.Comparison.comparisonBox dlo dhi t0 t1 = U := by
        ext z
        simp [PParabolic.Analysis.Comparison.comparisonBox,U,PParabolic.Analysis.Comparison.spatialBox]
      rw [hboxU]
      exact hqcont.mono hUsubK
    · change PParabolic.IsWeakSolution p U q
      exact hqWeak
  have hqcontBox : ContinuousOn q (closure (PParabolic.Analysis.Comparison.comparisonBox dlo dhi t0 t1)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure dlo dhi ht01]
    exact hqcont
  have hcomparison (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ) :
      ∀ z ∈ U, ((q z : ℝ) : EReal) ≤ v.val z := by
    intro z hz
    have hvSuper : PParabolic.IsSuperparabolic p Q v.val := v.property.1
    have hcmp := hvSuper.2.2.2 dlo dhi t0 t1 hD1 ht01
      (by
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure dlo dhi ht01]
        exact hD1Q) q hqcontBox hqPara (by
        intro y hy
        rcases y with ⟨x,t⟩
        rcases hy with hybottom | hyside
        · rcases hybottom with ⟨hyx, hytime⟩
          have htime : t = t0 := Set.mem_singleton_iff.mp hytime
          have hyK : (x,t0) ∈ K := ⟨hyx,⟨le_rfl,ht01.le⟩⟩
          have hyQ : (x,t0) ∈ Q := hKQ hyK
          rw [htime,hqbottom x hyx]
          exact (hφP x hyx).trans (hPbelowV v (x,t0) hyQ)
        · rcases hyside with ⟨hyfront, hytime⟩
          have hyQ : (x,t) ∈ Q := hKQ ⟨frontier_subset_closure hyfront, hytime⟩
          rw [hqlateral x hyfront t hytime]
          simpa using (v.property.2 (x,t) hyQ).1)
      z hz
    exact hcmp
  let g : PParabolic.Space n × ℝ → EReal := fun z => if z ∈ U then (q z : EReal) else ⊥
  have hgLsc : LowerSemicontinuousOn g Q := by
    intro z hzQ
    by_cases hzU : z ∈ U
    · have hqcontU : ContinuousOn q U := hqcont.mono hUsubK
      have hqAt : ContinuousAt (fun y => (q y : EReal)) z :=
        (continuous_coe_real_ereal.comp_continuousOn hqcontU).continuousAt
          (hUopen.mem_nhds hzU)
      apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq
        hqAt.continuousWithinAt.lowerSemicontinuousWithinAt hzQ
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hzU)] with y hy
      simp [g,hy]
    · apply lowerSemicontinuousWithinAt_iff_le_liminf.mpr
      simp [g,hzU]
  have hgRaw : ∀ z ∈ Q, g z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := by
    intro z hzQ
    by_cases hzU : z ∈ U
    · have hqle : ((q z : ℝ) : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := by
        change ((q z : ℝ) : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, v.val z
        apply le_iInf
        intro v
        exact hcomparison v z hzU
      simpa [g,hzU] using hqle
    · simp [g,hzU]
  have hEnv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
  intro z hz
  have hzU : z ∈ U := hz
  have hgP := hEnv.2.2 g hgLsc hgRaw z (hKQ (hUsubK hzU))
  simpa [g,hzU,Q,C,ψ,PParabolic.balayage] using hgP


theorem _root_.PParabolic.Capacity.Internal.Necessity.boxContact_exterior_majorant_use_for_cutoff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp τ : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff)
    (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (hC : ∀ i, clo i ≤ chi i)
    (hCint : ∀ i, clo i < chi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn w (closure G ×ˢ Set.Icc s (T+1)) ∧
      PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) w ∧
      (∀ x ∈ closure G, w (x,s) = 0) ∧
      (∀ x ∈ frontier G, x ∈ C → ∀ t (ht : t ∈ Set.Icc s (T+1)),
        w (x,t) = amp * cutoff ⟨t, ht⟩) ∧
      (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v (closure G ×ˢ Set.Icc s (T+1)) →
        PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) v →
        (∀ x ∈ closure G, v (x,s) = 0) →
        (∀ x ∈ frontier G, x ∈ C → ∀ t (ht : t ∈ Set.Icc s (T+1)),
          v (x,t) = amp * cutoff ⟨t, ht⟩) →
        (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1), v (x,t) = 0) →
        ∀ z ∈ closure G ×ˢ Set.Icc s (T+1), v z = w z) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ G ×ˢ Set.Ioo s T,
        (w z : EReal) ≤ v z) := by
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (clo i) (chi i))
  let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  obtain ⟨w, hwcont, hwWeak, hWbottom, hWinner, hWouter, hWuniq, _hbound⟩ :=
    Wiener.Necessity.boxContact_annular_E1_source_for_cutoff hn p hp dlo dhi clo chi hD1 hC
      hCint hcompact s T amp τ hsτ hτT hamp cutoff hcutoffCont
      hcutoffMono hcutoffS hcutoffOne
  have hcmp := Wiener.Necessity.boxContact_annular_majorant_comparison_for_cutoff hn p hp R b s T amp τ
    hR hbs hsτ hτT hamp cutoff hcutoffMono hcutoffS hcutoffOne
    dlo dhi clo chi hD1 hC hcompact hD1Q w hwcont hwWeak hWbottom hWinner hWouter
  refine ⟨w, hwcont, hwWeak, hWbottom, hWinner, hWouter, hWuniq, ?_⟩
  intro v hv z hz
  exact hcmp v hv z hz



/-- Assuming `hq0weak`, `hq0cont`, `hφone`, `hbottom0`, and `hside0`, time
translation gives a solution on a later unit interval with the asserted lower
bound near the contact set. -/
private theorem box_contact_translate_q0_source {n : ℕ} (p : PParabolic.Exponent)
    (dlo dhi : PParabolic.Space n) (T σ τ amp ε : ℝ)
    (C N0 N1 Nm : Set (PParabolic.Space n)) (φ : PParabolic.Space n → ℝ)
    (q0 : PParabolic.Space n × ℝ → ℝ)
    (hσ : 0 < σ) (hτT : τ < T) (hε : 0 < ε)
    (hN0open : IsOpen N0) (hCN0 : C ⊆ N0)
    (hCcompact : IsCompact C)
    (hN0N1 : closure N0 ⊆ N1) (hN1Nm : closure N1 ⊆ Nm)
    (hNmD1 : Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi)
    (hφone : ∀ x ∈ N0, φ x = amp-ε/2)
    (hq0cont : ContinuousOn q0
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1))
    (hq0weak : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) q0)
    (hbottom0 : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x)
    (hside0 : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Set.Icc 0 1, q0 (x,t) = 0) :
    ∃ ρ t0 : ℝ, ∃ Nε : Set (PParabolic.Space n), ∃ q : PParabolic.Space n × ℝ → ℝ,
      0 < ρ ∧ ρ ≤ 1 ∧ T-σ < t0 ∧ τ < t0 ∧ t0 < T ∧ T-t0 < ρ/2 ∧
      IsOpen Nε ∧ C ⊆ Nε ∧ closure Nε ⊆ N0 ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1)) q ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc t0 (t0+1), q (x,t) = 0) ∧
      (∀ x ∈ Nε, ∀ t ∈ Set.Icc t0 (t0+ρ), q (x,t) ≥ amp-ε) ∧
      ∀ x t, q (x,t) = q0 (x,t-t0) := by
  classical
  let K0 : Set (PParabolic.Space n × ℝ) :=
    closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1
  have hK0compact : IsCompact K0 :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).prod isCompact_Icc
  have hq0uniform : UniformContinuousOn q0 K0 := by
    apply hK0compact.uniformContinuousOn_of_continuous
    exact hq0cont
  obtain ⟨Nε,hNεopen,hCNε,hNεN0,_hNεcompact⟩ :=
    exists_open_between_and_isCompact_closure hCcompact hN0open hCN0
  obtain ⟨δ,hδ,hδmod⟩ :=
    (Metric.uniformContinuousOn_iff.mp hq0uniform) (ε/2) (by linarith)
  let ρ : ℝ := min (δ/2) (1/2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by
    dsimp [ρ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρone : ρ ≤ 1 := by
    dsimp [ρ]
    linarith [min_le_right (δ/2) (1/2)]
  let t0 : ℝ := T-min (ρ/4) (min (σ/2) ((T-τ)/2))
  have ht0lower : T-σ < t0 := by
    dsimp [t0]
    have hmin : min (ρ/4) (min (σ/2) ((T-τ)/2)) ≤ σ/2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have ht0afterτ : τ < t0 := by
    dsimp [t0]
    have hmin : min (ρ/4) (min (σ/2) ((T-τ)/2)) ≤ (T-τ)/2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < T-τ := sub_pos.mpr hτT
    linarith
  have ht0upper : t0 < T := by
    dsimp [t0]
    have hmin : 0 < min (ρ/4) (min (σ/2) ((T-τ)/2)) := by
      apply lt_min
      · positivity
      · apply lt_min
        · linarith
        · linarith [hτT]
    linarith
  have ht0gap : T-t0 < ρ/2 := by
    dsimp [t0]
    have hmin : min (ρ/4) (min (σ/2) ((T-τ)/2)) ≤ ρ/4 := min_le_left _ _
    linarith
  let q : PParabolic.Space n × ℝ → ℝ := fun z => q0 (z.1,z.2-t0)
  let Q0 : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1
  have hQ0open : IsOpen Q0 := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi).prod isOpen_Ioo
  have hq0P : PParabolic.IsPParabolic p Q0 q0 := by
    refine ⟨hq0cont.mono ?_,hq0weak⟩
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx,ht.1.le,ht.2.le⟩
  have htranslated := PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_forward
    p Q0 hQ0open 1 1 (-t0) (by norm_num) (by norm_num) q0 hq0P
  have hqshiftweak : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1)) q := by
    change PParabolic.IsPParabolic p
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) (-t0) 1
        (1 ^ (2-p.val) * 1 ^ p.val)) ⁻¹' Q0)
      (fun z => 1⁻¹ * q0
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) (-t0) 1
          (1 ^ (2-p.val) * 1 ^ p.val) z)) at htranslated
    have hset : (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) (-t0) 1
        (1 ^ (2-p.val) * 1 ^ p.val)) ⁻¹' Q0 =
        PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1) := by
      ext z
      rcases z with ⟨x,t⟩
      simp [Q0, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    rw [hset] at htranslated
    have hfun : (fun z => 1⁻¹ * q0
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) (-t0) 1
          (1 ^ (2-p.val) * 1 ^ p.val) z)) = q := by
      funext z
      simp [q, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      congr 1
      ring_nf
    rw [hfun] at htranslated
    exact htranslated.2
  let shift : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,z.2-t0)
  have hshift : Continuous shift :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hshiftMap : Set.MapsTo shift
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) K0 := by
    intro z hz
    rcases z with ⟨x,t⟩
    have ht : t-t0 ∈ Set.Icc 0 1 := by
      constructor
      · exact sub_nonneg.mpr hz.2.1
      · calc
          t-t0 ≤ (t0+1)-t0 := sub_le_sub_right hz.2.2 t0
          _ = 1 := by ring
    exact ⟨hz.1,ht⟩
  have hqcont : ContinuousOn q
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) := by
    have hc := ContinuousOn.comp hq0cont hshift.continuousOn hshiftMap
    change ContinuousOn (q0 ∘ shift)
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1))
    exact hc
  have hbottom : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x := by
    intro x hx
    change q0 (x,t0-t0) = φ x
    simpa using hbottom0 x hx
  have hside : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Set.Icc t0 (t0+1), q (x,t) = 0 := by
    intro x hx t ht
    have ht' : t-t0 ∈ Set.Icc 0 1 := by
      constructor
      · exact sub_nonneg.mpr ht.1
      · calc
          t-t0 ≤ (t0+1)-t0 := sub_le_sub_right ht.2 t0
          _ = 1 := by ring
    change q0 (x,t-t0) = 0
    exact hside0 x hx (t-t0) ht'
  have hqLower : ∀ x ∈ Nε, ∀ t ∈ Set.Icc t0 (t0+ρ), q (x,t) ≥ amp-ε := by
    intro x hx t ht
    have hxN0 : x ∈ N0 := hNεN0 (subset_closure hx)
    have hxN1 : x ∈ N1 := hN0N1 (subset_closure hxN0)
    have hxNm : x ∈ Nm := hN1Nm (subset_closure hxN1)
    have hxD : x ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hNmD1 hxNm
    have htime : t-t0 ∈ Set.Icc 0 ρ := by
      constructor
      · exact sub_nonneg.mpr ht.1
      · calc
          t-t0 ≤ (t0+ρ)-t0 := sub_le_sub_right ht.2 t0
          _ = ρ := by ring
    have hxK0 : (x,0) ∈ K0 := ⟨subset_closure hxD, by simp⟩
    have hxtK0 : (x,t-t0) ∈ K0 := ⟨subset_closure hxD, ⟨htime.1, htime.2.trans hρone⟩⟩
    have htSmall : t-t0 ≤ ρ := htime.2
    have hdist : dist (x,t-t0) (x,0) < δ := by
      rw [Prod.dist_eq]
      have htabs : dist (t-t0) 0 = |t-t0| := by
        rw [Real.dist_eq]
        simp
      rw [dist_self, htabs, max_eq_right (abs_nonneg _), abs_of_nonneg htime.1]
      exact lt_of_le_of_lt htSmall hρδ
    have herr := hδmod (x,t-t0) hxtK0 (x,0) hxK0 hdist
    have hlow := hφone x hxN0
    have hclose : |q0 (x,t-t0) - q0 (x,0)| < ε/2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using herr
    have hqbottom : q0 (x,0) = amp-ε/2 := by
      rw [hbottom0 x (subset_closure hxD), hlow]
    rw [hqbottom] at hclose
    change q0 (x,t-t0) ≥ amp-ε
    have hdiff := (abs_lt.mp hclose).1
    linarith
  exact ⟨ρ,t0,Nε,q,hρ,hρone,ht0lower,ht0afterτ,ht0upper,ht0gap,
    hNεopen,hCNε,hNεN0,hqcont,hqshiftweak,hbottom,hside,hqLower,
    fun x t => rfl⟩

private theorem boxContact_bool_ne_cases (a b : Bool) (hne : a ≠ b) :
    (a = false ∧ b = true) ∨ (a = true ∧ b = false) := by
  cases a <;> cases b <;> simp_all

private theorem box_contact_q_e1_source_data_from_cutoff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp) (hε : 0 < ε)
    (hεa : ε < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    ∃ dlo dhi : PParabolic.Space n, ∃ σ : ℝ, ∃ N0 : Set (PParabolic.Space n),
      ∃ φ : PParabolic.Space n → ℝ, ∃ t0 ρ : ℝ, ∃ Nε : Set (PParabolic.Space n),
      ∃ q : PParabolic.Space n × ℝ → ℝ,
      (∀ i, dlo i < dhi i) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b
          ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t0)) ∧
      τ < t0 ∧ T-σ < t0 ∧ t0 < T ∧ 0 < ρ ∧ ρ ≤ 1 ∧ T-t0 < ρ/2 ∧
      IsOpen Nε ∧ C ⊆ Nε ∧ closure Nε ⊆ N0 ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (∀ x ∈ N0, φ x = amp-ε/2) ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1)) q ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc t0 (t0+1), q (x,t) = 0) ∧
      (∀ x ∈ Nε, ∀ t ∈ Set.Icc t0 (t0+ρ), q (x,t) ≥ amp-ε) ∧
      ∃ q0 : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q0 (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) q0 ∧
        (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x) ∧
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
          ∀ t ∈ Set.Icc 0 1, q0 (x,t) = 0) ∧
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) →
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) v →
          (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), v (x,0) = φ x) →
          (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
            ∀ t ∈ Set.Icc 0 1, v (x,t) = 0) →
          ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1, v z = q0 z) ∧
        ∀ x t, q (x,t) = q0 (x,t-t0) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  obtain ⟨_hsmall, hlarge⟩ := box_contact_step2_smooth_cutoff_source
    hn p hp R b s τ T amp ε hR hbs hsτ hτT hamp hε lo hi hCInterior hCube hCball
    cutoff hcutoffCont hcutoffMono hcutoffS hcutoffOne
  obtain ⟨dlo,dhi,σ,_hD1cube,hσ,Nm,_hNmOpen,_hCN,_hNsubset,hNmcompact,_hNmclosure,
      hD1Q,N0,N1,φ,hN0open,_hN1open,hCN0,hN0compact,hN0N1,
      _hN1compact,hN1Nm,hNmD1,hφcont,hφcompact,hφsupport,_hφrange,
      hφone,hφP⟩ := hlarge hεa
  have hD1 : ∀ i : Fin n, dlo i < dhi i := by
    rcases hCInterior with ⟨x,hxint⟩
    have hxC : x ∈ C := interior_subset hxint
    have hxN0 := hCN0 hxC
    have hxN1 : x ∈ N1 := hN0N1 (subset_closure hxN0)
    have hxNm : x ∈ Nm := hN1Nm (subset_closure hxN1)
    have hxD := hNmD1 hxNm
    exact fun i => by
      rcases hxD i with ⟨hlo,hhi⟩
      exact hlo.trans hhi
  let boxLo : Fin 1 → PParabolic.Space n := fun _ => dlo
  let boxHi : Fin 1 → PParabolic.Space n := fun _ => dhi
  have hbox : ∀ j : Fin 1, ∀ i : Fin n, boxLo j i < boxHi j i := by
    intro j i
    exact hD1 i
  have hfaces : ∀ i : Fin n, Function.Injective (fun k : Fin 1 × Bool =>
      if k.2 then boxHi k.1 i else boxLo k.1 i) := by
    intro i k l heq
    have hfirst : k.1 = l.1 := Subsingleton.elim _ _
    have hsecond : k.2 = l.2 := by
      by_contra hne
      have hcases : (k.2 = false ∧ l.2 = true) ∨
          (k.2 = true ∧ l.2 = false) :=
        boxContact_bool_ne_cases k.2 l.2 hne
      rcases hcases with ⟨hk,hl⟩ | ⟨hk,hl⟩
      · simp [boxLo,boxHi,hfirst,hk,hl] at heq
        have h := hD1 i
        linarith
      · simp [boxLo,boxHi,hfirst,hk,hl] at heq
        have h := hD1 i
        linarith
    exact Prod.ext hfirst hsecond
  have hDir := PParabolic.Dirichlet.Internal.Comparison.finite_distinct_box_union_dirichlet_source
    hn p hp boxLo boxHi hbox hfaces
  let D : Set (PParabolic.Space n) := ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (boxLo j) (boxHi j)
  have hD : D = PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      simpa [boxLo,boxHi] using hj
    · intro hx
      refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
      simpa [boxLo,boxHi] using hx
  let P0 : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {0}) ∪ (frontier D ×ˢ Set.Icc 0 1)
  let f0 : P0 → ℝ := fun z => φ z.1.1
  have hφcontinuous : Continuous φ := hφcont.continuous
  have hfcontinuous : Continuous f0 :=
    hφcontinuous.comp (continuous_fst.comp continuous_subtype_val)
  let f : C(P0,ℝ) := ⟨f0,hfcontinuous⟩
  have hdirichlet := hDir.2.2 0 1 (by norm_num : (0:ℝ)<1)
  obtain ⟨q0,hq0cont,hq0weak,hq0trace,hq0unique⟩ := hdirichlet.1 f
  have hφzero (x : PParabolic.Space n) (hx : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) : φ x = 0 := by
    have hxnot : x ∉ PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
      rw [PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi |>.frontier_eq] at hx
      exact hx.2
    have hxN1 : x ∉ N1 := fun hm =>
      hxnot (hNmD1 (hN1Nm (subset_closure hm)))
    apply image_eq_zero_of_notMem_tsupport
    intro hxsupport
    exact hxN1 (hφsupport hxsupport)
  have hbottom0 : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x := by
    intro x hx
    have hzP : (x,0) ∈ P0 := Or.inl ⟨by simpa [hD] using hx, by simp⟩
    have htrace := hq0trace (x,0) hzP
    change q0 (x,0) = φ x at htrace
    exact htrace
  have hside0 : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Set.Icc 0 1, q0 (x,t) = 0 := by
    intro x hx t ht
    have hzP : (x,t) ∈ P0 := Or.inr ⟨by simpa [hD] using hx, ht⟩
    have htrace := hq0trace (x,t) hzP
    change q0 (x,t) = φ x at htrace
    rw [hφzero x hx] at htrace
    exact htrace
  have hq0cont' : ContinuousOn q0
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) := by
    simpa [D, hD] using hq0cont
  have hq0weak' : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) q0 := by
    simpa [D, hD] using hq0weak
  obtain ⟨ρ,t0,Nε,q,hρ,hρone,ht0lower,ht0afterτ,ht0upper,ht0gap,hNεopen,hCNε,
      hNεN0,hqcont,hqshiftweak,hbottom,hside,hqLower,hqtranslate⟩ :=
    box_contact_translate_q0_source p dlo dhi T σ τ amp ε C N0 N1 Nm φ q0
      hσ hτT hε hN0open hCN0
      (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc))
      hN0N1 hN1Nm hNmD1 hφone hq0cont' hq0weak' hbottom0 hside0
  have hφPAt : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t0) := by
    intro x hx
    exact hφP t0 ⟨ht0lower,ht0upper⟩ x hx
  have hq0unique' : ∀ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) →
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) v →
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), v (x,0) = φ x) →
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc 0 1, v (x,t) = 0) →
      ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1, v z = q0 z := by
    intro v hvcont hvweak hbottomV hsideV
    have htrace : ∀ z (hz : z ∈ P0), v z = f ⟨z,hz⟩ := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with hz | hz
      · have hxc : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := by
          simpa only [D, hD] using hz.1
        have ht : t = 0 := by simpa using hz.2
        subst t
        change v (x,0) = φ x
        exact hbottomV x hxc
      · have hxf : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := by
          simpa only [D, hD] using hz.1
        have hval : φ x = 0 := hφzero x hxf
        change v (x,t) = φ x
        rw [hsideV x hxf t hz.2, hval]
    have hvcont' : ContinuousOn v (closure D ×ˢ Set.Icc 0 1) := by
      simpa only [D, hD] using hvcont
    have hvweak' : PParabolic.IsWeakSolution p
        (D ×ˢ Set.Ioo 0 1) v := by
      simpa only [D, hD] using hvweak
    simpa only [D, hD] using hq0unique v hvcont' hvweak' htrace
  refine ⟨dlo,dhi,σ,N0,φ,t0,ρ,Nε,q,hD1,hD1Q,hφPAt,ht0afterτ,ht0lower,ht0upper,hρ,hρone,ht0gap,
    hNεopen,hCNε,hNεN0,hφcont,hφcompact,hφone,hqcont,hqshiftweak,hbottom,hside,hqLower,
    q0,hq0cont',hq0weak',hbottom0,hside0,hq0unique',hqtranslate⟩

private theorem box_contact_q_e1_source_data_full_from_cutoff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp) (hε : 0 < ε)
    (hεa : ε < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    ∃ dlo dhi : PParabolic.Space n, ∃ σ : ℝ, ∃ Nm N0 N1 : Set (PParabolic.Space n),
      ∃ φ : PParabolic.Space n → ℝ, ∃ q0 : PParabolic.Space n × ℝ → ℝ, ∃ ρ : ℝ,
      ∃ Nε : Set (PParabolic.Space n), ∃ t0 : ℝ, ∃ q : PParabolic.Space n × ℝ → ℝ,
      0 < σ ∧
      (∀ i, dlo i < dhi i) ∧
      (∀ i j, dhi i - dlo i = dhi j - dlo j) ∧
      IsOpen Nm ∧ C ⊆ Nm ∧ Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      IsCompact (closure Nm) ∧ closure Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      IsOpen N0 ∧ C ⊆ N0 ∧ IsCompact (closure N0) ∧ closure N0 ⊆ N1 ∧
      IsOpen N1 ∧ IsCompact (closure N1) ∧ closure N1 ⊆ Nm ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ N1 ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ amp-ε/2) ∧
      (∀ x ∈ N0, φ x = amp-ε/2) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b
          ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t0)) ∧
      (∀ t0 ∈ Set.Ioo (T-σ) T, ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b
          ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t0)) ∧
      ContinuousOn q0 (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) q0 ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc 0 1, q0 (x,t) = 0) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) →
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) v →
        (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), v (x,0) = φ x) →
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
          ∀ t ∈ Set.Icc 0 1, v (x,t) = 0) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1, v z = q0 z) ∧
      0 < ρ ∧ ρ ≤ 1 ∧ IsOpen Nε ∧ C ⊆ Nε ∧
      IsCompact (closure Nε) ∧ closure Nε ⊆ N0 ∧
      τ < t0 ∧ T-σ < t0 ∧ t0 < T ∧ T-t0 < ρ/2 ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1)) q ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc t0 (t0+1), q (x,t) = 0) ∧
      (∀ x ∈ Nε, ∀ t ∈ Set.Icc t0 (t0+ρ), q (x,t) ≥ amp-ε) ∧
      ∀ x t, q (x,t) = q0 (x,t-t0)  := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  obtain ⟨_hsmall, hlarge⟩ := box_contact_step2_smooth_cutoff_source
    hn p hp R b s τ T amp ε hR hbs hsτ hτT hamp hε lo hi hCInterior hCube hCball
    cutoff hcutoffCont hcutoffMono hcutoffS hcutoffOne
  obtain ⟨dlo,dhi,σ,hD1cube,hσ,Nm,hNmOpen,hCN,hNsubset,hNmcompact,hNmclosure,
      hD1Q,N0,N1,φ,hN0open,hN1open,hCN0,hN0compact,hN0N1,
      hN1compact,hN1Nm,hNmD1,hφcont,hφcompact,hφsupport,hφrange,
      hφone,hφP⟩ := hlarge hεa
  have hD1 : ∀ i : Fin n, dlo i < dhi i := by
    rcases hCInterior with ⟨x,hxint⟩
    have hxC : x ∈ C := interior_subset hxint
    have hxN0 := hCN0 hxC
    have hxN1 : x ∈ N1 := hN0N1 (subset_closure hxN0)
    have hxNm : x ∈ Nm := hN1Nm (subset_closure hxN1)
    have hxD := hNmD1 hxNm
    exact fun i => by
      rcases hxD i with ⟨hlo,hhi⟩
      exact hlo.trans hhi
  let boxLo : Fin 1 → PParabolic.Space n := fun _ => dlo
  let boxHi : Fin 1 → PParabolic.Space n := fun _ => dhi
  have hbox : ∀ j : Fin 1, ∀ i : Fin n, boxLo j i < boxHi j i := by
    intro j i
    exact hD1 i
  have hfaces : ∀ i : Fin n, Function.Injective (fun k : Fin 1 × Bool =>
      if k.2 then boxHi k.1 i else boxLo k.1 i) := by
    intro i k l heq
    have hfirst : k.1 = l.1 := Subsingleton.elim _ _
    have hsecond : k.2 = l.2 := by
      by_contra hne
      have hcases : (k.2 = false ∧ l.2 = true) ∨
          (k.2 = true ∧ l.2 = false) :=
        boxContact_bool_ne_cases k.2 l.2 hne
      rcases hcases with ⟨hk,hl⟩ | ⟨hk,hl⟩
      · simp [boxLo,boxHi,hfirst,hk,hl] at heq
        have h := hD1 i
        linarith
      · simp [boxLo,boxHi,hfirst,hk,hl] at heq
        have h := hD1 i
        linarith
    exact Prod.ext hfirst hsecond
  have hDir := PParabolic.Dirichlet.Internal.Comparison.finite_distinct_box_union_dirichlet_source
    hn p hp boxLo boxHi hbox hfaces
  let D : Set (PParabolic.Space n) := ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (boxLo j) (boxHi j)
  have hD : D = PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      simpa [boxLo,boxHi] using hj
    · intro hx
      refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
      simpa [boxLo,boxHi] using hx
  let P0 : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {0}) ∪ (frontier D ×ˢ Set.Icc 0 1)
  let f0 : P0 → ℝ := fun z => φ z.1.1
  have hφcontinuous : Continuous φ := hφcont.continuous
  have hfcontinuous : Continuous f0 :=
    hφcontinuous.comp (continuous_fst.comp continuous_subtype_val)
  let f : C(P0,ℝ) := ⟨f0,hfcontinuous⟩
  have hdirichlet := hDir.2.2 0 1 (by norm_num : (0:ℝ)<1)
  obtain ⟨q0,hq0cont,hq0weak,hq0trace,hq0unique⟩ := hdirichlet.1 f
  have hφzero (x : PParabolic.Space n) (hx : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) : φ x = 0 := by
    have hxnot : x ∉ PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
      rw [PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi |>.frontier_eq] at hx
      exact hx.2
    have hxN1 : x ∉ N1 := fun hm =>
      hxnot (hNmD1 (hN1Nm (subset_closure hm)))
    apply image_eq_zero_of_notMem_tsupport
    intro hxsupport
    exact hxN1 (hφsupport hxsupport)
  have hbottom0 : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x := by
    intro x hx
    have hzP : (x,0) ∈ P0 := Or.inl ⟨by simpa [hD] using hx, by simp⟩
    have htrace := hq0trace (x,0) hzP
    change q0 (x,0) = φ x at htrace
    exact htrace
  have hside0 : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Set.Icc 0 1, q0 (x,t) = 0 := by
    intro x hx t ht
    have hzP : (x,t) ∈ P0 := Or.inr ⟨by simpa [hD] using hx, ht⟩
    have htrace := hq0trace (x,t) hzP
    change q0 (x,t) = φ x at htrace
    rw [hφzero x hx] at htrace
    exact htrace
  have hq0cont' : ContinuousOn q0
      (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) := by
    simpa [D, hD] using hq0cont
  have hq0weak' : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) q0 := by
    simpa [D, hD] using hq0weak
  obtain ⟨ρ,t0,Nε,q,hρ,hρone,ht0lower,ht0afterτ,ht0upper,ht0gap,hNεopen,hCNε,
      hNεN0,hqcont,hqshiftweak,hbottom,hside,hqLower,hqtranslate⟩ :=
    box_contact_translate_q0_source p dlo dhi T σ τ amp ε C N0 N1 Nm φ q0
      hσ hτT hε hN0open hCN0
      (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc))
      hN0N1 hN1Nm hNmD1 hφone hq0cont' hq0weak' hbottom0 hside0
  have hφPAt : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
      ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ (x,t0) := by
    intro x hx
    exact hφP t0 ⟨ht0lower,ht0upper⟩ x hx
  have hq0unique' : ∀ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) →
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) v →
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), v (x,0) = φ x) →
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc 0 1, v (x,t) = 0) →
      ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1, v z = q0 z := by
    intro v hvcont hvweak hbottomV hsideV
    have htrace : ∀ z (hz : z ∈ P0), v z = f ⟨z,hz⟩ := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with hz | hz
      · have hxc : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := by
          simpa only [D, hD] using hz.1
        have ht : t = 0 := by simpa using hz.2
        subst t
        change v (x,0) = φ x
        exact hbottomV x hxc
      · have hxf : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := by
          simpa only [D, hD] using hz.1
        have hval : φ x = 0 := hφzero x hxf
        change v (x,t) = φ x
        rw [hsideV x hxf t hz.2, hval]
    have hvcont' : ContinuousOn v (closure D ×ˢ Set.Icc 0 1) := by
      simpa only [D, hD] using hvcont
    have hvweak' : PParabolic.IsWeakSolution p
        (D ×ˢ Set.Ioo 0 1) v := by
      simpa only [D, hD] using hvweak
    simpa only [D, hD] using hq0unique v hvcont' hvweak' htrace
  have hNεclosureSub : closure Nε ⊆ closure N0 := hNεN0.trans subset_closure
  have hNεcompact : IsCompact (closure Nε) :=
    hN0compact.of_isClosed_subset isClosed_closure hNεclosureSub
  exact ⟨dlo,dhi,σ,Nm,N0,N1,φ,q0,ρ,Nε,t0,q,hσ,hD1,hD1cube,
    hNmOpen,hCN,hNmD1,hNmcompact,hNmclosure,hN0open,hCN0,hN0compact,hN0N1,
    hN1open,hN1compact,hN1Nm,hD1Q,hφcont,hφcompact,hφsupport,hφrange,hφone,
    hφPAt,hφP,hq0cont',hq0weak',hbottom0,hside0,hq0unique',hρ,hρone,
    hNεopen,hCNε,hNεcompact,hNεN0,ht0afterτ,ht0lower,ht0upper,ht0gap,
    hqcont,hqshiftweak,hbottom,hside,hqLower,hqtranslate⟩

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_q_e1_solution_producer_from_cutoff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp) (hε : 0 < ε)
    (hεa : ε < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    C.Nonempty ∧
    (∀ i : Fin n, lo i < hi i) ∧
    ∃ dlo dhi : PParabolic.Space n, ∃ σ : ℝ, ∃ Nm N0 N1 : Set (PParabolic.Space n),
      ∃ φ : PParabolic.Space n → ℝ, ∃ q0 : PParabolic.Space n × ℝ → ℝ, ∃ ρ : ℝ,
      ∃ Nε : Set (PParabolic.Space n), ∃ t0 : ℝ, ∃ q : PParabolic.Space n × ℝ → ℝ,
      0 < σ ∧
      (∀ i, dlo i < dhi i) ∧
      (∀ i j, dhi i - dlo i = dhi j - dlo j) ∧
      IsOpen Nm ∧ C ⊆ Nm ∧ Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      IsCompact (closure Nm) ∧ closure Nm ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      IsOpen N0 ∧ C ⊆ N0 ∧ IsCompact (closure N0) ∧ closure N0 ⊆ N1 ∧
      IsOpen N1 ∧ IsCompact (closure N1) ∧ closure N1 ⊆ Nm ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ N1 ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ amp-ε/2) ∧
      (∀ x ∈ N0, φ x = amp-ε/2) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b
          ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t0)) ∧
      (∀ t0 ∈ Set.Ioo (T-σ) T, ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b
          ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t0)) ∧
      ContinuousOn q0 (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) q0 ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc 0 1, q0 (x,t) = 0) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1) →
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo 0 1) v →
        (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), v (x,0) = φ x) →
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
          ∀ t ∈ Set.Icc 0 1, v (x,t) = 0) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc 0 1, v z = q0 z) ∧
      0 < ρ ∧ ρ ≤ 1 ∧ IsOpen Nε ∧ C ⊆ Nε ∧
      IsCompact (closure Nε) ∧ closure Nε ⊆ N0 ∧
      τ < t0 ∧ T-σ < t0 ∧ t0 < T ∧ T-t0 < ρ/2 ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1)) q ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc t0 (t0+1), q (x,t) = 0) ∧
      (∀ x ∈ Nε, ∀ t ∈ Set.Icc t0 (t0+ρ), q (x,t) ≥ amp-ε) ∧
      ∀ x t, q (x,t) = q0 (x,t-t0) := by
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  have hCne : C.Nonempty := by
    rcases hCInterior with ⟨x, hx⟩
    exact ⟨x, interior_subset hx⟩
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
  exact ⟨hCne, hCside, Wiener.Necessity.box_contact_q_e1_source_data_full_from_cutoff hn p hp R b s τ T amp ε hR hbs hsτ hτT hamp hε hεa lo hi hCInterior hCube hCball cutoff hcutoffCont hcutoffMono hcutoffS hcutoffOne⟩

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_q_comparison_use_from_source_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s τ T amp ε : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp) (hε : 0 < ε)
    (hεa : ε < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (cutoff : Set.Icc s (T+1) → ℝ)
    (hcutoffCont : Continuous cutoff) (hcutoffMono : Monotone cutoff)
    (hcutoffS : cutoff ⟨s, ⟨le_rfl, by linarith⟩⟩ = 0)
    (hcutoffOne : ∀ t : Set.Icc s (T+1), τ ≤ t.val → cutoff t = 1) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    C.Nonempty ∧
    (∀ i : Fin n, lo i < hi i) ∧
    ∃ dlo dhi : PParabolic.Space n, ∃ σ : ℝ, ∃ N0 : Set (PParabolic.Space n),
      ∃ φ : PParabolic.Space n → ℝ, ∃ t0 ρ : ℝ, ∃ Nε : Set (PParabolic.Space n),
      ∃ q : PParabolic.Space n × ℝ → ℝ,
      (∀ i, dlo i < dhi i) ∧
      T-σ < t0 ∧ t0 < T ∧ 0 < ρ ∧ T-t0 < ρ/2 ∧
      IsOpen Nε ∧ C ⊆ Nε ∧ closure Nε ⊆ N0 ∧
      closure Nε ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (∀ x ∈ N0, φ x = amp-ε/2) ∧
      (∀ t0 ∈ Set.Ioo (T-σ) T, ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ((φ x : ℝ) : EReal) ≤ PParabolic.balayage p R b ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) (x,t0)) ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1)) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+1)) q ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Set.Icc t0 (t0+1), q (x,t) = 0) ∧
      (∀ x ∈ Nε, ∀ t ∈ Set.Icc t0 (t0+ρ), q (x,t) ≥ amp-ε) ∧
      ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+ρ),
        ((q z : ℝ) : EReal) ≤ PParabolic.balayage p R b
          ((C ×ˢ Set.Icc s T).indicator (fun _ => amp)) z := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  have hCne : C.Nonempty := by
    rcases hCInterior with ⟨x, hx⟩
    exact ⟨x, interior_subset hx⟩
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
  refine ⟨hCne, hCside, ?_⟩
  have hproducer :=
    PParabolic.Capacity.Internal.Necessity.box_contact_q_e1_solution_producer_from_cutoff hn p hp R b s τ T amp ε
      hR hbs hsτ hτT hamp hε hεa lo hi hCInterior hCube hCball
      cutoff hcutoffCont hcutoffMono hcutoffS hcutoffOne
  rcases hproducer with ⟨_hCneSource, _hCsideSource, hproducerPackage⟩
  obtain ⟨dlo,dhi,σ,Nm,N0,N1,φ,q0,ρ,Nε,t0,q,
      hσ,hD1,hD1cube,hNmOpen,hCN,hNmD1,hNmcompact,hNmclosure,
      hN0open,hCN0,hN0compact,hN0N1,hN1open,hN1compact,hN1Nm,hD1Q,
      hφcont,hφcompact,hφsupport,hφrange,hφone,hφPAt,hφPAll,
      hq0cont,hq0weak,hbottom0,hside0,hq0unique,
      hρ,hρone,hNεopen,hCNε,hNεcompact,hNεN0,
      ht0afterτ,ht0lower,ht0upper,ht0gap,hqcont,hqweak,hbottom,hside,
      hqLower,hqtranslate⟩ := hproducerPackage
  have hNεD1 : closure Nε ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
    intro x hx
    exact hNmD1 (hN1Nm (subset_closure (hN0N1 (subset_closure (hNεN0 hx)))))
  have htimeIncl : Set.Icc t0 (t0+1) ⊆ Set.Icc s (T+1) := by
    intro t ht
    constructor
    · exact (hsτ.trans ht0afterτ).le.trans ht.1
    · exact ht.2.trans (by linarith)
  have hD1Q' : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc t0 (t0+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    exact hD1Q ⟨hz.1,htimeIncl hz.2⟩
  have hqcmp := Wiener.Necessity.boxContact_q_comparison_helper_from_site_data hn p hp R b s T amp
    t0 (t0+1) hR (by linarith) lo hi dlo dhi hD1 φ hD1Q' q
    ⟨hqcont,hqweak,hbottom,hside⟩ hφPAt
  have hqcmpShort : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo t0 (t0+ρ),
      ((q z : ℝ) : EReal) ≤ PParabolic.balayage p R b ψ z := by
    intro z hz
    apply hqcmp z
    have htop : t0+ρ ≤ t0+1 := by
      calc
        t0+ρ = ρ+t0 := by ring
        _ ≤ 1+t0 := add_le_add_left hρone t0
        _ = t0+1 := by ring
    exact ⟨hz.1, ⟨hz.2.1, lt_of_lt_of_le hz.2.2 htop⟩⟩
  exact ⟨dlo,dhi,σ,N0,φ,t0,ρ,Nε,q,hD1,ht0lower,ht0upper,hρ,ht0gap,
    hNεopen,hCNε,hNεN0,hNεD1,hφcont,hφcompact,hφone,hφPAll,hqcont,hqweak,hbottom,hside,
    hqLower,hqcmpShort⟩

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

/-- Assuming `hF` gives integrability, `hθmeas` measurability, `hθbound` the
uniform cutoff bound, `hθzero` support in shrinking neighborhoods of `T`, and
`hslice` a null time slice, the cutoff integrals against `F` tend to zero. -/
private theorem boxContact_dominated_shrinking_time_factor
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (time : α → ℝ) (T : ℝ) (F : α → ℝ)
    (hF : Integrable F μ) (δ : ℕ → ℝ)
    (_hδpos : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ)
    (hθmeas : ∀ k, AEStronglyMeasurable (fun x => θ k (time x)) μ)
    (hθbound : ∀ k t, ‖θ k t‖ ≤ 1)
    (hθzero : ∀ k t, 2 * δ k ≤ |t-T| → θ k t = 0)
    (hslice : μ {x | time x = T} = 0) :
    Tendsto (fun k => ∫ x, θ k (time x) * F x ∂μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => ∫ x, θ k (time x) * F x ∂μ) atTop
      (𝓝 (∫ x, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun k => (hθmeas k).mul hF.1) hF.norm
    · intro k
      exact Eventually.of_forall fun x => by
        change ‖θ k (time x) * F x‖ ≤ ‖F x‖
        rw [norm_mul]
        calc
          ‖θ k (time x)‖ * ‖F x‖ ≤ 1 * ‖F x‖ :=
            mul_le_mul_of_nonneg_right (hθbound k (time x)) (norm_nonneg _)
          _ = ‖F x‖ := one_mul _
    · filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hslice] with x hx
      have htne : time x ≠ T := by
        intro heq
        apply hx
        simp [heq]
      have hdist : 0 < |time x-T| := abs_pos.mpr (sub_ne_zero.mpr htne)
      have hsmall : ∀ᶠ k in atTop, δ k < |time x-T|/2 :=
        hδ.eventually_lt_const (half_pos hdist)
      exact tendsto_const_nhds.congr' (hsmall.mono fun k hk => by
        have h2δ : 2 * δ k ≤ |time x-T| := by linarith
        have hzero := hθzero k (time x) h2δ
        simp [hzero])
  simpa only [integral_zero] using hlim

private theorem box_contact_step3_box_product_test_riesz_identity {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T)
    (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η)
    (hηsupport : tsupport η ⊆ PParabolic.euclideanBall (n := n) R)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hθsupport : tsupport θ ⊆ Set.Ioi b) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
    let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
    let d : PParabolic.CapacityDatum n := {
      radius := R
      bottom := b
      top := T+1
      height := amp
      compactSet := K
      radius_pos := hR
      bottom_lt_top := by linarith
      height_pos := hamp
      isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
      subset := by
        intro z hz
        rcases z with ⟨x,t⟩
        rcases hz with ⟨hx,ht⟩
        rcases ht with ⟨htlo,hthi⟩
        change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
        exact ⟨hCball hx, by constructor <;> linarith⟩
    }
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p R b ψ z).toReal) G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
        (∫ z : PParabolic.Capacity.continuation d, η z.val.1 * θ z.val.2 ∂μ) =
          ∫ z in PParabolic.Capacity.continuation d,
            -((PParabolic.balayage p R b ψ z).toReal) *
                (η z.1 * deriv θ z.2) +
              θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ
    (fun i : Fin n => Set.Icc (lo i) (hi i))
  let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
  let d : PParabolic.CapacityDatum n := {
    radius := R
    bottom := b
    top := T+1
    height := amp
    compactSet := K
    radius_pos := hR
    bottom_lt_top := by linarith
    height_pos := hamp
    isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
    subset := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      rcases ht with ⟨htlo,hthi⟩
      change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
      exact ⟨hCball hx, by constructor <;> linarith⟩
  }
  have hψ : PParabolic.Capacity.obstacle d = ψ := rfl
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p R b ψ z).toReal
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Set.Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨_, _, _, _, hmeasure⟩ := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hUniqueSource : ∃! μ : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ := by
    simpa [U,P,d,PParabolic.Capacity.obstacle,ψ] using hmeasure
  obtain ⟨μ, hμ, hμuniq⟩ := hUniqueSource
  obtain ⟨hμloc, hμregular, G, hG, hRiesz⟩ := hμ
  have hG' : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G := by
    simpa [P,d,PParabolic.Capacity.obstacle,ψ] using hG
  have hRiesz' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
        ∫ z : U, φ.val z.val ∂μ := by
    exact hRiesz
  let test : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ,
      fun z hz => by
        rcases (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz) with ⟨hx,ht⟩
        exact ⟨hηsupport hx, hθsupport ht⟩⟩
  have hformula (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z =
        -P z * (η z.1 * deriv θ z.2) +
          θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ) z = _
    unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hη hθ]
    rw [inner_smul_right]
  have htestIdentity' := (hRiesz' test).2
  have hproduct :
      (∫ z : U, η z.val.1 * θ z.val.2 ∂μ) =
        ∫ z in U,
          -P z * (η z.1 * deriv θ z.2) +
            θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    calc
      (∫ z : U, η z.val.1 * θ z.val.2 ∂μ) =
        ∫ z : U, test.val z.val ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rfl
      _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z := htestIdentity'.symm
      _ = ∫ z in U,
        -P z * (η z.1 * deriv θ z.2) +
          θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
          exact hformula z
  refine ⟨μ, ⟨hμloc,hμregular,G,hG',hRiesz',?_⟩, ?_⟩
  · simpa [P,U,d,ψ,K,C] using hproduct
  · intro ν hν
    apply hμuniq ν
    rcases hν with ⟨hνloc,hνregular,Gν,hGν,hRieszν,_hproduct⟩
    exact ⟨hνloc,hνregular,Gν,hGν,hRieszν⟩

end Wiener.Necessity
