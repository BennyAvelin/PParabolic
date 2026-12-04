/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Capacity.SuperToWeak
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

/-! Locally bounded superparabolic functions are weak supersolutions. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem superparabolic_restrict_open_local {n : ℕ} {p : PParabolic.Exponent}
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

private theorem locally_bounded_on_compact_neighborhood_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ B : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ B)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ O, |u y| ≤ B := by
  classical
  choose V hV B hB using fun z : K => hloc z.val (hKU z.property)
  choose N hNV hN hzN using fun z : K => mem_nhds_iff.mp (hV z)
  let O (z : K) : Set (PParabolic.Space n × ℝ) := N z ∩ U
  have hO (z : K) : IsOpen (O z) := (hN z).inter hU
  have hzO (z : K) : z.val ∈ O z := ⟨hzN z, hKU z.property⟩
  have hcover : K ⊆ ⋃ z : K, O z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO hcover
  let W : Set (PParabolic.Space n × ℝ) := ⋃ z ∈ s, O z
  have hWopen : IsOpen W := by
    dsimp [W]
    apply isOpen_iUnion
    intro z
    apply isOpen_iUnion
    intro hz
    exact hO z
  have hKW : K ⊆ W := hs
  have hWU : W ⊆ U := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
    exact hyz.2
  let C : ℝ := ∑ z ∈ s, |B z|
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC (y : PParabolic.Space n × ℝ) (hy : y ∈ W) : |u y| ≤ C := by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
    have hybound := hB z y ⟨hNV z hyz.1, hyz.2⟩
    have hsum : |B z| ≤ ∑ x ∈ s, |B x| :=
      Finset.single_le_sum (fun x _ => abs_nonneg (B x)) hz
    exact hybound.trans ((le_abs_self (B z)).trans hsum)
  exact ⟨W, hWopen, hKW, hWU, C, hC0, hC⟩

/-- The local construction paragraph: infimal-convolution minorants, a compact
cutoff, continuous obstacle potentials, their order and limits, and the raw
weak supersolution on the inner open set. -/
private theorem local_superparabolic_weak_proof_step_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (R b T : ℝ) (hR : 0 < R) (hbT : b < T)
    (hQ'c : IsCompact (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)))
    (hQ'U : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) ⊆ U)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ B : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ B)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q))
    (hQQ' : closure Q ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) :
    ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧
      closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) ⊆ O ∧ O ⊆ U ∧
    ∃ m M : ℝ, m ≤ M ∧
      (∀ z ∈ O, m ≤ u z ∧ u z ≤ M) ∧
      LowerSemicontinuousOn (fun z => u z + (-m))
        (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)) ∧
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p Q (fun z => u z + (-m)) H ∧
      ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (χ : PParabolic.Space n × ℝ → ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (Uj : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j, Continuous (h j) ∧
          ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
            0 ≤ h j z ∧ h j z ≤ u z + (-m)) ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
          Monotone (fun j => h j z) ∧
            Tendsto (fun j => h j z) atTop (𝓝 (u z + (-m)))) ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ∧
        (∀ z, χ z ∈ Icc 0 1) ∧
        (∀ᶠ z in 𝓝ˢ (closure Q), χ z = 1) ∧
        (∀ j z, ψ j z = χ z * h j z) ∧
        (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ∧
          ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ M-m) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T,
          ψ j z ≤ u z + (-m)) ∧
        (∀ z ∈ Q, Tendsto (fun j => ψ j z) atTop (𝓝 (u z + (-m)))) ∧
        (∀ j, ContinuousOn (Uj j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (Uj j)) ∧
        (∀ j, ∀ z ∈ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T,
          0 ≤ Uj j z ∧ Uj j z ≤ M-m ∧ ψ j z ≤ Uj j z) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T,
          ψ j z ≤ Uj j z ∧ Uj j z ≤ u z + (-m)) ∧
        (∀ z ∈ Q, Tendsto (fun j => Uj j z) atTop (𝓝 (u z + (-m)))) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (ψ j) z =
            (Uj j z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (ψ j)) z =
            (Uj j z : EReal)) ∧
        (∀ j z, h j z = sInf (Set.range fun y : closure (PParabolic.euclideanBall R) ×ˢ Icc b T =>
          (u y.1 + (-m)) + (j : ℝ) * dist z y.1)) := by
  classical
  let Q' : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  let K : Set (PParabolic.Space n × ℝ) := closure Q'
  have hK : IsCompact K := by simpa [K, Q'] using hQ'c
  have hKU : K ⊆ U := hQ'U
  obtain ⟨O, hO, hQ'O, hOU, B, hB0, hB⟩ :=
    locally_bounded_on_compact_neighborhood_source U hU u hloc K hK hKU
  let m : ℝ := -B
  let M : ℝ := B
  have hmM : m ≤ M := by
    dsimp [m, M]
    linarith [hB0]
  have hboundO (z : PParabolic.Space n × ℝ) (hz : z ∈ O) : m ≤ u z ∧ u z ≤ M := by
    have hbz := abs_le.mp (hB z hz)
    simpa [m, M] using hbz
  have hbound (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : m ≤ u z ∧ u z ≤ M :=
    hboundO z (hQ'O hz)
  let w : PParabolic.Space n × ℝ → ℝ := fun z => u z + (-m)
  have hQ'open : IsOpen Q' := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQ'K : Q' ⊆ K := subset_closure
  have hQ'V : Q' ⊆ U := hQ'K.trans hKU
  have hQ'nonempty : Q'.Nonempty := by
    refine ⟨(0, (b+T)/2), ?_⟩
    change (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall R ∧ (b+T)/2 ∈ Ioo b T
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simpa using hR
    · constructor <;> linarith
  obtain ⟨z0, hz0⟩ := hQ'nonempty
  have hMminusm : 0 ≤ M-m := by
    have hb0 := hbound z0 (hQ'K hz0)
    linarith
  have ha : 0 ≤ M-m := hMminusm
  have hwls : LowerSemicontinuousOn w K := by
    have hreal : LowerSemicontinuousOn u K := by
      intro z hz t ht
      have hh := (hu.1.mono hKU) z hz (t : EReal) (EReal.coe_lt_coe_iff.mpr ht)
      filter_upwards [hh] with y hy
      exact EReal.coe_lt_coe_iff.mp hy
    exact hreal.add lowerSemicontinuousOn_const
  have hwls_source : LowerSemicontinuousOn (fun z => u z + (-m)) (closure Q') := by
    have hsubset : closure Q' ⊆ K := fun z hz => hz
    simpa [w] using hwls.mono hsubset
  refine ⟨O, hO, hQ'O, hOU, m, M, hmM, hboundO, hwls_source, ?_⟩
  have hwbound (z : PParabolic.Space n × ℝ) (hz : z ∈ K) :
      0 ≤ w z ∧ w z ≤ M-m := by
    have hbz := hbound z hz
    dsimp [w]
    constructor <;> linarith
  have hws : PParabolic.IsSuperparabolic p Q' (fun z => (w z : EReal)) := by
    exact superparabolic_restrict_open_local
      (PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p U u hu (-m)) hQ'open hQ'V
  have hQK' : Q' ⊆ K := hQ'K
  obtain ⟨H, hH, h, χ, ψ, Uj, hh, hlim, hχ, hcχ, hsχ, hχ01, hχone,
      hψeq, hψprops, hψw, hψlim, hUjCW, hUjBounds, hUjOrder, hUjLimit,
      hUjBottom, hUjLateral, hUjWeakMinimality, hUjSuperparabolic,
      hUjGeneralMinimality, hUjFullPackage, hform⟩ :=
    PParabolic.Obstacle.Internal.Comparison.local_nonnegative_bounded_superparabolic_weak_source
      hn p hp R b T (M-m) hR hbT ha K hK hQK' w hwls hwbound hws
      Q hQ hQc hQQ'
  refine ⟨H, ?_, h, χ, ψ, Uj, ?_, ?_, hχ, hcχ, hsχ, hχ01, hχone,
    hψeq, hψprops, ?_, hψlim, hUjCW, hUjBounds, ?_, hUjLimit, ?_, ?_⟩
  · simpa [w] using hH
  · simpa [w] using hh
  · simpa [w] using hlim
  · simpa [w] using hψw
  · simpa [w] using hUjOrder
  · intro j z hz
    exact (hUjFullPackage j).2.2.2.2.2.2.2.2.2.2.2 z hz
  · simpa [w] using hform

/-- Assuming `hu` is superparabolic and `hb` gives local boundedness, `u` is a
weak supersolution on the open domain in the stated exponent range. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.local_superparabolic_weak_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hb : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    PParabolic.IsWeakSupersolution p U u := by
  exact PParabolic.IsSuperparabolic.isWeakSupersolution hn p hp U hU u hu hb

end Wiener.Comparison
