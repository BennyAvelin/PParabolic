/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.Analysis.SmoothApproximation.DilationLimits
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Obstacle.Capacity.LocalSuperparabolicWeak
public import PParabolic.Perron.Comparison.LowerPoissonModificationProofSteps
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.Regularity.Singular.Lower.CanonicalComparison
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener

/-- An inward homothety moves the whole closed coordinate box strictly inside
its original open box, including the faces. -/
private theorem coordinateBox_inward_homothety_compact {n : ℕ}
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) {a : ℝ} (ha : 1 < a) :
    IsCompact ((fun y : PParabolic.Space n => (fun i => (lo i + hi i) / 2) +
      a⁻¹ • (y - (fun i => (lo i + hi i) / 2))) ''
        closure (PParabolic.Analysis.Comparison.spatialBox lo hi)) ∧
    ((fun y : PParabolic.Space n => (fun i => (lo i + hi i) / 2) +
      a⁻¹ • (y - (fun i => (lo i + hi i) / 2))) ''
        closure (PParabolic.Analysis.Comparison.spatialBox lo hi)) ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi := by
  let m : PParabolic.Space n := fun i => (lo i + hi i) / 2
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hi0 : 0 < a⁻¹ := inv_pos.mpr ha0
  have hi1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  constructor
  · exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).image (by fun_prop)
  · rintro x ⟨y, hy, rfl⟩ i
    have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds lo hi hy i
    have hmlo : lo i < m i := by dsimp [m]; linarith [hbox i]
    have hmhi : m i < hi i := by dsimp [m]; linarith [hbox i]
    have hl := mul_nonneg hi0.le (sub_nonneg.mpr hb.1)
    have hu := mul_nonneg hi0.le (sub_nonneg.mpr hb.2)
    have hml := mul_pos (sub_pos.mpr hi1) (sub_pos.mpr hmlo)
    have hmu := mul_pos (sub_pos.mpr hi1) (sub_pos.mpr hmhi)
    change lo i < m i + a⁻¹ * (y i - m i) ∧
      m i + a⁻¹ * (y i - m i) < hi i
    constructor <;> nlinarith only [hl, hu, hml, hmu]


/-- A global Sobolev function that vanishes almost everywhere outside the
closed coordinate box restricts to the genuine zero-trace Sobolev space.
The value and physical gradient are retained as almost-everywhere classes. -/
private theorem coordinateBox_zeroTrace_of_global_support {n : ℕ}
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (u : PParabolic.FunctionSpaces.W1pFunction (univ : Set (PParabolic.Space n)) p.q)
    (hu : ∀ᵐ x ∂volume, x ∉ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) → u.toFun x = 0) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Analysis.Comparison.spatialBox lo hi) p.q,
      w.toFun =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)] u.toFun ∧
      w.grad = u.grad := by
  classical
  let B := PParabolic.Analysis.Comparison.spatialBox lo hi
  let K := closure B
  let m : PParabolic.Space n := fun i => (lo i + hi i) / 2
  let F : PParabolic.Space n → ℝ := K.indicator u.toFun
  have hB : IsOpen B := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hK : IsCompact K := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi
  have hF : F =ᵐ[volume] u.toFun := by
    filter_upwards [hu] with x hx
    by_cases h : x ∈ K
    · simp only [F, indicator_of_mem h]
    · simp only [F, indicator_of_notMem h, hx h]
  have hFu : MemLp u.toFun p.q volume := by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.memLp
  have hFm : MemLp F p.q volume := hFu.ae_eq hF.symm
  have hG (i : Fin n) : MemLp (fun x => u.grad x i) p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.gradMemLp i
  have hFw : PParabolic.FunctionSpaces.HasWeakGradientOn univ F u.grad := by
    apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (U := univ) ?_ (fun _ => EventuallyEq.rfl) u.hasWeakGradient
    simpa only [Measure.restrict_univ] using hF.symm
  let a : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 1 < a k := by
    dsimp [a]
    exact lt_add_of_pos_right _ (by positivity)
  have halim : Tendsto a atTop (𝓝 1) := by
    simpa only [a, add_zero] using
      (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let f : ℕ → PParabolic.Space n → ℝ := fun k x => F (m + a k • (x - m))
  let g : ℕ → PParabolic.Space n → PParabolic.Space n := fun k x => a k • u.grad (m + a k • (x - m))
  have hf (k : ℕ) : MemLp (f k) p.q volume := by
    refine ⟨PParabolic.Analysis.Internal.aestronglyMeasurable_centered_dilation hFm.1 m (zero_lt_one.trans (ha k)), ?_⟩
    exact (PParabolic.Analysis.Internal.eLpNorm_centered_dilation_le m hFm (ha k).le).trans_lt hFm.eLpNorm_lt_top
  have hg (k : ℕ) (i : Fin n) : MemLp (fun x => g k x i) p.q volume := by
    have hm : MemLp (fun x => u.grad (m + a k • (x - m)) i) p.q volume := by
      refine ⟨PParabolic.Analysis.Internal.aestronglyMeasurable_centered_dilation (hG i).1 m (zero_lt_one.trans (ha k)), ?_⟩
      exact (PParabolic.Analysis.Internal.eLpNorm_centered_dilation_le m (hG i) (ha k).le).trans_lt (hG i).eLpNorm_lt_top
    simpa only [g, Pi.smul_apply, smul_eq_mul] using hm.const_mul (a k)
  have hw (k : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn B (f k) (g k) := by
    let b : PParabolic.Space n := (1 - a k) • m
    have heq (x : PParabolic.Space n) : b + a k • x = m + a k • (x - m) := by
      ext i
      change (1-a k)*m i + a k*x i = m i + a k*(x i-m i)
      ring
    have ht := PParabolic.FunctionSpaces.Internal.weakGradient_affine_smul (D := (univ : Set (PParabolic.Space n)))
      MeasurableSet.univ hFw b (zero_lt_one.trans (ha k))
    simp only [preimage_univ] at ht
    have ht' := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ B) ht
    simpa only [f, g, heq] using ht'
  have hcompact (k : ℕ) :
      IsCompact ((fun y : PParabolic.Space n => m + (a k)⁻¹ • (y-m)) '' K) ∧
      ((fun y : PParabolic.Space n => m + (a k)⁻¹ • (y-m)) '' K) ⊆ B := by
    simpa only [m, K, B] using coordinateBox_inward_homothety_compact lo hi hbox (ha k)
  have hsupport (k : ℕ) (x : PParabolic.Space n) :
      x ∉ (fun y : PParabolic.Space n => m + (a k)⁻¹ • (y-m)) '' K → f k x = 0 := by
    intro hx
    by_contra hn
    have hy : m + a k • (x-m) ∈ K := by
      by_contra hy
      apply hn
      simp only [f, F, indicator_of_notMem hy]
    apply hx
    refine ⟨m + a k • (x-m), hy, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans (ha k)).ne',
      one_smul, add_sub_cancel]
  have hex (k : ℕ) : ∃ w : PParabolic.FunctionSpaces.W10pFunction B p.q,
      w.toFun = f k ∧ w.grad = g k := by
    let uk : PParabolic.FunctionSpaces.W1pFunction B p.q :=
      { toFun := f k
        grad := g k
        memLp := (hf k).restrict B
        gradMemLp := fun i => (hg k i).restrict B
        hasWeakGradient := hw k }
    obtain ⟨wk, hwk⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p hB
      (hcompact k).1 (hcompact k).2 uk (Eventually.of_forall (hsupport k))
    exact ⟨wk, congrArg PParabolic.FunctionSpaces.W1pFunction.toFun hwk, congrArg PParabolic.FunctionSpaces.W1pFunction.grad hwk⟩
  choose w hwv hwg using hex
  have hval : Tendsto (fun k => eLpNorm (fun x => (w k).toFun x - F x)
      p.q (volume.restrict B)) atTop (𝓝 0) := by
    have hglo := PParabolic.Analysis.Internal.tendsto_eLpNorm_centered_dilation_sub p m hFm a
      (fun k => zero_lt_one.trans (ha k)) halim
    have hres : Tendsto (fun k => eLpNorm (fun x => f k x - F x)
        p.q (volume.restrict B)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglo
        (fun _ => zero_le)
      intro k
      exact eLpNorm_restrict_le _ _ _ _
    simpa only [hwv] using hres
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (w k).grad x i - u.grad x i) p.q (volume.restrict B)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => eLpNorm
        (fun x => u.grad x i - u.grad x i) p.q volume) atTop (𝓝 0) := by simp
    have hd := PParabolic.Analysis.Internal.tendsto_eLpNorm_centered_dilation_sub p m (hG i) a
      (fun k => zero_lt_one.trans (ha k)) halim
    have hglo := (PParabolic.Analysis.Internal.tendsto_eLpNorm_scaled_centered_dilation_approximation Fact.out m
      (hG i) (fun _ => hG i) hconst a (fun k => (ha k).le) halim hd).2
    have hres : Tendsto (fun k => eLpNorm (fun x => g k x i - u.grad x i)
        p.q (volume.restrict B)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglo
        (fun _ => zero_le)
      intro k
      exact eLpNorm_restrict_le _ _ _ _
    simpa only [hwg] using hres
  obtain ⟨v, hv, hvgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p (hFm.restrict B)
    (fun i => (hG i).restrict B) w hval hgrad
  refine ⟨v, ?_, hvgrad⟩
  rw [hv]
  exact hF.filter_mono (ae_mono Measure.restrict_le_self)


/-- Local Sobolev data on an enclosing open region, vanishing on the open
collar outside the closed coordinate box, give the box zero-trace class.
The same value and physical gradient are retained on the box. -/
private theorem coordinateBox_zeroTrace_of_collar {n : ℕ}
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hKD : closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D,
      x ∉ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) → u.toFun x = 0) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Analysis.Comparison.spatialBox lo hi) p.q,
      w.toFun =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)] u.toFun ∧
      ∀ i, (fun x => w.grad x i) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)]
        (fun x => u.grad x i) := by
  let B := PParabolic.Analysis.Comparison.spatialBox lo hi
  let K := closure B
  have hK : IsCompact K := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi
  have hBD : B ⊆ D := subset_closure.trans hKD
  let U := PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension p hD hK hKD u hu
  have hUzero : ∀ᵐ x ∂volume, x ∉ K → U.toFun x = 0 := by
    have h := (ae_restrict_iff' hD.measurableSet).mp hu
    filter_upwards [h] with x hx hxK
    by_cases hxD : x ∈ D
    · simp only [U, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension_toFun, indicator_of_mem hxD, hx hxD hxK]
    · simp only [U, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension_toFun, indicator_of_notMem hxD]
  obtain ⟨w, hw, hwg⟩ := coordinateBox_zeroTrace_of_global_support p lo hi hbox U hUzero
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw, ae_restrict_mem (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).measurableSet]
      with x hx hxB
    simpa only [U, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension_toFun, indicator_of_mem (hBD hxB)] using hx
  · intro i
    filter_upwards [ae_restrict_mem (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).measurableSet]
      with x hxB
    rw [hwg]
    simp only [U, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension_grad, indicator_of_mem (hBD hxB)]


/-- A Bochner Sobolev profile on an enclosing region, whose values vanish
almost everywhere on the collar, restricts to zero-trace classes at almost
every time. The restricted profile remains in the original Bochner Lp space. -/
private theorem coordinateBox_zeroTrace_profile_of_collar {n : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hKD : closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ⊆ D)
    (z : α → PParabolic.Sobolev p hD) (hz : MemLp z p.q μ)
    (hzero : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict D,
      x ∉ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) → (z t).val.fst x = 0) :
    ∃ Z : α → PParabolic.Sobolev p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi),
      MemLp Z p.q μ ∧
      (∀ᵐ t ∂μ, (Z t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)) ∧
      (∀ t, ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)]
        (z t).val.fst) ∧
      (∀ t, ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)]
        (z t).val.snd) := by
  let B := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hB : IsOpen B := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hBD : B ⊆ D := subset_closure.trans hKD
  let R := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hB hBD
  refine ⟨fun t => R (z t), R.comp_memLp' hz, ?_, ?_, ?_⟩
  · filter_upwards [hzero] with t ht
    let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := (z t).val.fst
        grad := fun x i => (z t).val.snd x i
        memLp := Lp.memLp (z t).val.fst
        gradMemLp := fun i => (Lp.memLp (z t).val.snd).eval_piLp i
        hasWeakGradient := (z t).property }
    obtain ⟨w, hwv, hwg⟩ := coordinateBox_zeroTrace_of_collar p lo hi hbox hD hKD u ht
    refine ⟨w, ?_, ?_⟩
    · exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hD hB hBD (z t)).trans hwv.symm
    · filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hD hB hBD (z t),
        ae_all_iff.mpr hwg] with x hx hg
      rw [hx]
      apply PiLp.ext
      intro i
      exact (hg i).symm
  · intro t
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hD hB hBD (z t)
  · intro t
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hD hB hBD (z t)


/-- An almost-everywhere zero-trace Sobolev profile has a Bochner Lp
representative in the literal zero-trace carrier, retaining the entire pair. -/
private theorem zeroTraceProfile_of_ae_graph {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (Z : α → PParabolic.Sobolev p hD) (hZ : MemLp Z p.q μ)
    (hgraph : ∀ᵐ t ∂μ, (Z t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD) :
    ∃ Q : α → PParabolic.FunctionSpaces.ZeroTraceClass p hD, MemLp Q p.q μ ∧
      ∀ᵐ t ∂μ, (Q t).val = (Z t).val := by
  classical
  let Q : α → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t =>
    if ht : (Z t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD then ⟨(Z t).val, ht⟩ else 0
  have hQ : (fun t => (Q t).val) =ᵐ[μ] (fun t => (Z t).val) := by
    filter_upwards [hgraph] with t ht
    simp only [Q, dif_pos ht]
  have hpair : MemLp (fun t => (Z t).val) p.q μ :=
    (PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp_memLp' hZ
  have hQsm : AEStronglyMeasurable Q μ :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hpair.aestronglyMeasurable.congr hQ.symm)
  exact ⟨Q, hpair.congr_norm hQsm (hQ.symm.fun_comp norm), hQ⟩

end Wiener

namespace Wiener.Capacity

private theorem null_rigidity_weak_component_outer_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (xlo xhi ylo yhi : PParabolic.Space n) (t0 s T b : ℝ)
    (hyy : ∀ i, ylo i < yhi i)
    (hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox xlo xhi)
    (ht0s : t0 < s) (hsT : s < T) (hTb : T < b)
    (hQU : closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆ U)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 b, v z ≤ 0) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆ V ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ V ∧ V ⊆ U ∧
      ∃ (c : ℝ) (h : PParabolic.Space n × ℝ → ℝ) (W : PParabolic.Space n × ℝ → ℝ),
        b < c ∧
        (∃ (hsc : s < c) (hne : (PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c).Nonempty)
          (hlower : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c))
          (seq : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c)) ∧
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) (seq k) ∧
            ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c,
              seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant ylo yhi s c hyy hsc hne v hlower k ζ) ∧
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c,
            Monotone (fun k => seq k z) ∧ (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
        PParabolic.IsSuperparabolic p V (fun z => (W z : EReal)) ∧
        (∃ N : ℝ, ∀ z ∈ V, |W z| ≤ N) ∧
        (∀ z ∈ V, W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z) ∧
        PParabolic.IsWeakSupersolution p V W ∧
        ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) h ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b,
          W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z ∧
          PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z = h z ∧
          h z ≤ v z ∧ v z ≤ 0 ∧ ∃ N : ℝ, |h z| ≤ N) := by
  classical
  have hsb : s < b := lt_trans hsT hTb
  have hQcompact : IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure ylo yhi hsb]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).prod isCompact_Icc
  have hOB : t0 < b := ht0s.trans hsb
  have hOcompact : IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b)) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi hOB]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact xlo xhi).prod isCompact_Icc
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).mp
      (hQcompact.union hOcompact).isBounded
  let V : Set (PParabolic.Space n × ℝ) := U ∩ Metric.ball (0 : PParabolic.Space n × ℝ) (R + 1)
  have hQball : closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆
      Metric.ball (0 : PParabolic.Space n × ℝ) (R + 1) := by
    intro z hz
    have hzR : dist z (0 : PParabolic.Space n × ℝ) ≤ R := by
      have hzClosed : z ∈ Metric.closedBall (0 : PParabolic.Space n × ℝ) R := hR (Or.inl hz)
      simpa [dist_comm] using (Metric.mem_closedBall.mp hzClosed)
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hzR (by linarith))
  have hQV : closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆ V := by
    intro z hz
    exact ⟨hQU hz, hQball hz⟩
  have hOV : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ V := by
    intro z hz
    refine ⟨hOU hz, ?_⟩
    have hzR : dist z (0 : PParabolic.Space n × ℝ) ≤ R := by
      have hzClosed : z ∈ Metric.closedBall (0 : PParabolic.Space n × ℝ) R := hR (Or.inr hz)
      simpa [dist_comm] using (Metric.mem_closedBall.mp hzClosed)
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hzR (by linarith))
  have hVopen : IsOpen V := hU.inter Metric.isOpen_ball
  have hVbounded : Bornology.IsBounded V :=
    Metric.isBounded_ball.subset inter_subset_right
  have hVU : V ⊆ U := fun _ hz => hz.1
  have hQnonempty : (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b).Nonempty := by
    let x : PParabolic.Space n := fun i => (ylo i + yhi i) / 2
    have hx : x ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi := by
      intro i
      exact ⟨left_lt_add_div_two.mpr (hyy i), add_div_two_lt_right.mpr (hyy i)⟩
    have ht : (s + b) / 2 ∈ Ioo s b :=
      ⟨left_lt_add_div_two.mpr hsb, add_div_two_lt_right.mpr hsb⟩
    exact ⟨(x, (s + b) / 2), hx, ht.1, ht.2⟩
  obtain ⟨zQ, hzQ⟩ := hQnonempty
  have hVnonempty : V.Nonempty := ⟨zQ, hQV (subset_closure hzQ)⟩
  have hvV : PParabolic.IsSuperparabolic p V (fun z => (v z : EReal)) := by
    refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
    · intro z hz
      apply mem_closure_iff.mpr
      intro N hN hzN
      obtain ⟨y, hyN⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
        (N ∩ V) (hN.inter hVopen) ⟨hzN, hz⟩
      exact ⟨y, ⟨hyN.1.1, ⟨hyN.1.2, hyN.2.2⟩⟩⟩
    · intro a d s' t' had hst hbox h hcont hpara hbd z hz
      exact hv.2.2.2 a d s' t' had hst (hbox.trans hVU) h hcont hpara hbd z hz
  have hboundV : ∀ z ∈ V, |v z| ≤ M := fun z hz => hbound z (hVU hz)
  obtain ⟨c, hsc, hne, hbc, hCU, P, hPw, _horder⟩ :=
    PParabolic.Perron.Internal.Comparison.exists_lower_poisson_modification_with_boundary_and_order
      hn p hp V hVnonempty hVbounded hVopen ylo yhi s b hyy hsb hQV
  obtain ⟨hlower, hseq, h, hdata, hmonoSup, hhC, hhP, hPformula, hPsuper,
      hPbound, _hPle, _hfront, _hperron⟩ := hPw ⟨v, hvV, ⟨M, hboundV⟩⟩
  let S := {u : PParabolic.Space n × ℝ → ℝ //
    PParabolic.IsSuperparabolic p V (fun z => (u z : EReal)) ∧
      ∃ M : ℝ, ∀ z ∈ V, |u z| ≤ M}
  let w : S := ⟨v, hvV, ⟨M, hboundV⟩⟩
  let W : PParabolic.Space n × ℝ → ℝ := P w
  obtain ⟨N, hN⟩ := hPbound
  have hlocalW : ∀ z ∈ V, ∃ V' : Set (PParabolic.Space n × ℝ), V' ∈ 𝓝 z ∧
      ∃ B : ℝ, ∀ y ∈ V' ∩ V, |W y| ≤ B := by
    intro z hz
    refine ⟨V, hVopen.mem_nhds hz, N, ?_⟩
    intro y hy
    exact hN y hy.2
  have hWweak : PParabolic.IsWeakSupersolution p V W :=
    PParabolic.Obstacle.Internal.Comparison.local_superparabolic_weak_source hn p hp V hVopen W hPsuper hlocalW
  have hPpatch (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
      W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z := by
    dsimp [W, w, S]
    simpa [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch] using hPformula z hz
  have hseqUpper (k : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) : hseq k z ≤ v z := by
    apply EReal.coe_le_coe_iff.mp
    apply hvV.2.2.2 ylo yhi s c hyy hsc hCU (hseq k) (hdata k).1 (hdata k).2.1
    · intro ζ hζ
      rw [(hdata k).2.2 ζ hζ]
      exact EReal.coe_le_coe_iff.mpr
        (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le ylo yhi s c hyy hsc hne v hlower k ζ hζ)
    · exact hz
  have hUpper (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) : h z ≤ v z := by
    apply EReal.coe_le_coe_iff.mp
    rw [(hmonoSup z hz).2]
    apply iSup_le
    intro k
    exact EReal.coe_le_coe_iff.mpr (hseqUpper k z hz)
  have hQtoC : PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b ⊆
      PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hbc⟩
  have hQactive (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) :
      z ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b :=
    ⟨hz.1, hz.2.1, hz.2.2.le⟩
  have hQpatch (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) :
      PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z = h z := by
    simp [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, hQactive z hz]
  have hQle (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) : h z ≤ v z :=
    hUpper z (hQtoC hz)
  have hQnonpos (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) : v z ≤ 0 := by
    apply hnonpos z
    exact ⟨hB' (subset_closure hz.1), lt_trans ht0s hz.2.1, hz.2.2⟩
  have hQW (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) : W z = h z := by
    rw [hPpatch z (hQV (subset_closure hz))]
    exact hQpatch z hz
  have hQhbound (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) : |h z| ≤ N := by
    rw [← hQW z hz]
    exact hN z (hQV (subset_closure hz))
  refine ⟨V, hVopen, hVbounded, hQV, hOV, hVU, c, h, W, hbc, ?_, hPsuper,
    ⟨N, hN⟩, ?_, hWweak, hhC.mono hQtoC, hhP, ?_⟩
  · exact ⟨hsc, hne, hlower, hseq, hdata, hmonoSup⟩
  · intro z hz
    exact hPpatch z hz
  · intro z hz
    exact ⟨hPpatch z (hQV (subset_closure hz)), hQpatch z hz,
      hQle z hz, hQnonpos z hz, ⟨N, hQhbound z hz⟩⟩


/-- Assuming `hv` is superparabolic, `hbound` bounds `v` on `U`, `hnonpos` gives
the stated nonpositivity, and `hzero` gives almost-everywhere vanishing through
time `T`, there is a bounded open set containing the comparison box with the
stated lower-Poisson patch, weak supersolution, and energy profile. -/
private theorem null_rigidity_zeroTrace_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (xlo xhi ylo yhi : PParabolic.Space n) (t0 s T b : ℝ)
    (hyy : ∀ i, ylo i < yhi i)
    (hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox xlo xhi)
    (ht0s : t0 < s) (hsT : s < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 T)), v z = 0) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ V ∧ V ⊆ U ∧
      ∃ (c : ℝ) (h W : PParabolic.Space n × ℝ → ℝ),
        b < c ∧
        (∃ (hsc : s < c) (hne : (PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c).Nonempty)
          (hlower : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c))
          (seq : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c)) ∧
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) (seq k) ∧
            ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c,
              seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant ylo yhi s c hyy hsc hne v hlower k ζ) ∧
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c,
            Monotone (fun k => seq k z) ∧ (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
        PParabolic.IsSuperparabolic p V (fun z => (W z : EReal)) ∧
        (∃ N : ℝ, ∀ z ∈ V, |W z| ≤ N) ∧
        (∀ z ∈ V, W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z) ∧
        PParabolic.IsWeakSupersolution p V W ∧
        ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) h ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b,
          W z = h z ∧ h z ≤ v z ∧ v z ≤ 0) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T h G ∧
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T h G ∧
        ∃ Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi),
          MemLp Q p.q (volume.restrict (Ioo s T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s T),
            ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => h (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s T),
            ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => G (x,t)) := by
  classical
  let B := PParabolic.Analysis.Comparison.spatialBox xlo xhi
  let B' := PParabolic.Analysis.Comparison.spatialBox ylo yhi
  have hsb : s < b := hsT.trans hTb
  have htb : t0 < b := ht0s.trans hsb
  have hQO : closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆
      closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure ylo yhi hsb,
      PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi htb]
    exact prod_mono (hB'.trans subset_closure) (Icc_subset_Icc ht0s.le le_rfl)
  have hQU : closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆ U := hQO.trans hOU
  obtain ⟨V, hVopen, hVbounded, hQV, hOV, hVU, c, h, W, hbc,
      hpin, hWsuper, hWbound, hWsource, hWweak, hhC, hhP, hpatch⟩ :=
    null_rigidity_weak_component_outer_source hn p hp U hU xlo xhi ylo yhi t0 s T b
      hyy hB' ht0s hsT hTb hQU hOU v hv M hbound hnonpos
  have hBopen : IsOpen B := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen xlo xhi
  have hB'open : IsOpen B' := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B s T)) := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hsT.ne]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact xlo xhi).prod isCompact_Icc
  have hsub : closure (PParabolic.spaceTimeCylinder B s T) ⊆ V := by
    apply Set.Subset.trans _ hOV
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hsT.ne,
      PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi htb]
    exact prod_mono Subset.rfl (Icc_subset_Icc ht0s.le hTb.le)
  obtain ⟨z, hz, hzW⟩ := hWweak.1.2 B hBopen s T hsT hcompact hsub
  have hzero' : ∀ᵐ z ∂(volume.restrict (B ×ˢ Ioo s T)), v z = 0 :=
    hzero.filter_mono (ae_mono (Measure.restrict_mono
      (prod_mono Subset.rfl (Ioo_subset_Ioo ht0s.le le_rfl)) le_rfl))
  have hWzero : ∀ᵐ z ∂(volume.restrict (B ×ˢ Ioo s T)),
      z.1 ∉ closure B' → W z = 0 := by
    filter_upwards [hzero', ae_restrict_mem (hBopen.prod isOpen_Ioo).measurableSet]
      with z hz hzc hx
    have hzV : z ∈ V := hsub (subset_closure hzc)
    have hx' : z.1 ∉ B' := fun hy => hx (subset_closure hy)
    have hnq : z ∉ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b := fun hzq => hx' hzq.1
    rw [hWsource z hzV]
    simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, if_neg hnq] using hz
  have hsection : ∀ᵐ t ∂volume.restrict (Ioo s T),
      ∀ᵐ x ∂volume.restrict B, x ∉ closure B' → W (x,t) = 0 := by
    have hprod : ∀ᵐ z ∂((volume.restrict B).prod (volume.restrict (Ioo s T))),
        z.1 ∉ closure B' → W z = 0 := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hWzero
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hzcollar : ∀ᵐ t ∂volume.restrict (Ioo s T),
      ∀ᵐ x ∂volume.restrict B, x ∉ closure B' → (z t).val.fst x = 0 := by
    filter_upwards [hsection, hzW] with t ht hzt
    filter_upwards [ht, hzt] with x hx heq hxB
    rw [heq]
    exact hx hxB
  obtain ⟨Z, hZ, hZgraph, hZvalue, _hZgradient⟩ :=
    coordinateBox_zeroTrace_profile_of_collar (volume.restrict (Ioo s T)) p ylo yhi
      hyy hBopen hB' z hz hzcollar
  obtain ⟨Q, hQ, hQvalue⟩ := zeroTraceProfile_of_ae_graph
    (volume.restrict (Ioo s T)) p hB'open Z hZ hZgraph
  have hΩV : PParabolic.spaceTimeCylinder B' s T ⊆ V := by
    intro q hq
    apply hQV
    apply subset_closure
    exact ⟨hq.1, hq.2.1, hq.2.2.trans hTb⟩
  have hΩc : PParabolic.spaceTimeCylinder B' s T ⊆ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c := by
    intro q hq
    exact ⟨hq.1, hq.2.1, hq.2.2.trans (hTb.trans hbc)⟩
  have hΩopen : IsOpen (PParabolic.spaceTimeCylinder B' s T) := hB'open.prod isOpen_Ioo
  have hΩcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B' s T)) := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hsT.ne]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).prod isCompact_Icc
  have hΩclosure : closure (PParabolic.spaceTimeCylinder B' s T) ⊆ V := by
    apply Set.Subset.trans _ hQV
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hsT.ne,
      PParabolic.Equation.Internal.Comparison.comparisonBox_closure ylo yhi hsb]
    exact prod_mono Subset.rfl (Icc_subset_Icc le_rfl hTb.le)
  have hWh : W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T] h := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem hΩopen.measurableSet] with q hq
    exact (hpatch q ⟨hq.1, hq.2.1, hq.2.2.trans hTb⟩).1.trans
      (hpatch q ⟨hq.1, hq.2.1, hq.2.2.trans hTb⟩).2.1
  obtain ⟨G, hGV, _hGsign⟩ := hWweak.2
  have hEGW := hGV.2 B' hB'open s T hsT hΩcompact hΩclosure
  have hEG : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B' s T h G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEGW) hWh EventuallyEq.rfl)
  have hGΩ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder B' s T) h G := by
    refine ⟨hGV.1.mono_measure (Measure.restrict_mono hΩV le_rfl), ?_⟩
    intro D hD a d had hc hs
    have he := hGV.2 D hD a d had hc (hs.trans hΩV)
    have heq : W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] h := by
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d ≤
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact Measure.restrict_mono (subset_closure.trans hs) le_rfl
      exact ae_mono hmeasure hWh
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := he) heq EventuallyEq.rfl)
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder B' s T) h := by
    refine ⟨hhP.2.1.1.mono_measure (Measure.restrict_mono hΩc le_rfl), ?_⟩
    intro D hD a d had hc hs
    exact hhP.2.1.2 D hD a d had hc (hs.trans hΩc)
  obtain ⟨H, hH, hHeq⟩ := hhP.2.2
  have hHΩ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder B' s T) h H := by
    exact ⟨hH.1.mono_measure (Measure.restrict_mono hΩc le_rfl),
      fun D hD a d had hc hs => hH.2 D hD a d had hc (hs.trans hΩc)⟩
  obtain ⟨J, _hJm, _hJE, _hJi, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩopen h hlocal
  have hHG : H =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder B' s T)] G :=
    (huniq H hHΩ.1 hHΩ.2).1.symm.trans (huniq G hGΩ.1 hGΩ.2).1
  have hsol : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p B' s T h G := by
    refine ⟨⟨hEG.value_memLp.1, hEG.gradient_memLp.1, ?_⟩, ?_⟩
    · intro D hD hc hDB a d hsa had hdT
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEG) (subset_closure.trans hDB)
        (fun _ ht => ⟨hsa.trans ht.1, ht.2.trans hdT⟩))
    · intro φ
      let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) :=
        ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hΩc⟩
      have heq := hHeq ψ
      have hi : (∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ q
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T) =
          ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h H φ q
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T := by
        apply integral_congr_ae
        have hHG' : H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T] G := by
          simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
            ← Measure.volume_eq_prod, PParabolic.spaceTimeCylinder] using hHG
        filter_upwards [hHG'] with q hq
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hq]
      have hφc : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder B' s c := by
        intro q hq
        exact hΩc (φ.property.2.2 hq)
      rw [hi, PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p h H φ.property.2.2,
        ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p h H hφc]
      change (∫ q in B' ×ˢ Ioo s c, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h H φ.val q) = 0 at heq
      simpa only [PParabolic.spaceTimeCylinder, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod] using heq
  have hQsource : ∀ᵐ t ∂volume.restrict (Ioo s T),
      ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B'] fun x => h (x,t) := by
    filter_upwards [hQvalue, hzW, ae_restrict_mem measurableSet_Ioo] with t ht hzt htI
    have hzrestrict : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B']
        fun x => W (x,t) := hzt.filter_mono (ae_mono (Measure.restrict_mono
          (subset_closure.trans hB') le_rfl))
    filter_upwards [hZvalue t, hzrestrict,
      ae_restrict_mem hB'open.measurableSet] with x hxZ hxW hxB
    rw [ht, hxZ, hxW]
    exact (hpatch (x,t) ⟨hxB, htI.1, htI.2.trans hTb⟩).1.trans
      (hpatch (x,t) ⟨hxB, htI.1, htI.2.trans hTb⟩).2.1
  have hB'bounded : Bornology.IsBounded B' :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).isBounded.subset subset_closure
  obtain ⟨zG, _hzG, hzGshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hEG) hB'open hB'bounded)
  have hQgradient : ∀ᵐ t ∂volume.restrict (Ioo s T),
      ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B'] fun x => G (x,t) := by
    filter_upwards [hQsource, hzGshare] with t hQt hzGt
    have he : PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hB'open (Q t) = zG t := by
      apply PParabolic.Sobolev.value_injective p hB'open
      apply Lp.ext
      exact hQt.trans hzGt.1.symm
    have hg : (Q t).val.snd = (zG t).val.snd :=
      congrArg (fun q : PParabolic.Sobolev p hB'open => q.val.snd) he
    rw [hg]
    exact hzGt.2
  refine ⟨V, hVopen, hVbounded, hOV, hVU, c, h, W, hbc, hpin,
    hWsuper, hWbound, hWsource, hWweak, hhC, hhP, ?_, G, hEG, hsol, Q, hQ,
    hQsource, hQgradient⟩
  intro q hq
  obtain ⟨h1, h2, h3, h4, _⟩ := hpatch q hq
  exact ⟨h1.trans h2, h3, h4⟩

end Wiener.Capacity

namespace Wiener.LocalEnergy.Weak.Trace
open Wiener.Evolution

/-- A bounded homogeneous solution with an actual zero-trace Bochner profile
has its physical flux as distributional dual derivative and a continuous L²
energy path. Both the profile and the flux are the original ones. -/
private theorem zeroTrace_solution_energy_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ} (hbt : b < T)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T u g) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho) (hQ : MemLp Q p.q (volume.restrict (Ioo b T)))
    (hQu : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t))
    (hQg : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |u y| ≤ M) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp P d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖P t‖^2 - (1/2 : ℝ) * ‖P s‖^2 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => E.symm (Q t.val)
  have hwLp : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    E.symm.toContinuousLinearMap.comp_memLp' (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hQ)
  have hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) := by
    have hu' := (ae_restrict_iff_subtype measurableSet_Ioo).mp hQu
    filter_upwards [hu'] with t ht
    simpa only [w, E, PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp, PParabolic.FunctionSpaces.DirichletSpace.fromClass] using ht
  have hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val) := by
    have hg' := (ae_restrict_iff_subtype measurableSet_Ioo).mp hQg
    filter_upwards [hg'] with t ht
    simpa only [w, E, PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.gradientLp, PParabolic.FunctionSpaces.DirichletSpace.fromClass] using ht
  have hrawbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |u (x,t.val)| ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound)
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hm := ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).comp_memLp' hwLp).1
    apply MemLp.of_bound hm (measureUnivNNReal (PParabolic.FunctionSpaces.spatialMeasure D) ^ (2 : ℝ≥0∞).toReal⁻¹ * M)
    filter_upwards [hu, hrawbound] with t ht hMt
    apply Lp.norm_le_of_ae_bound hM
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t), ht, hMt] with x hx hu0 hMx
    change ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) x‖ ≤ M
    rw [hx, hu0]
    simpa only [Real.norm_eq_abs] using hMx
  have hflux : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (g (y.1,y.2.val)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.memLp_pFlux p (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp)
  obtain ⟨F,hF,hFsec⟩ := PParabolic.Analysis.Internal.exists_lp_sections p.dual _ hflux
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun t => -PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (F t)
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb)).comp_memLp' hF).neg
  have hdphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hFsec] with t ht
    intro v
    change -(PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (F t) v) = _
    rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp hH hd
    intro psi hpsi hcpsi hspsi phi hphi hcphi hsphi
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth psi hpsi hcpsi hspsi
    have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] psi :=
      (v.toValueLp_ae hp).trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae psi hpsi hcpsi hspsi)
    have hvg : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient psi :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae psi hpsi hcpsi hspsi
    have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, u (x,t)*psi x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv phi t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
      apply integral_congr_ae
      filter_upwards [hu] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t), ht, hv] with x hx hy hz
      rw [hx,hy,hz]
      simp only [Real.inner_apply,mul_comm]
    have hright : -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v*phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient psi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D)*phi t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp,← integral_neg]
      apply integral_congr_ae
      filter_upwards [hdphys] with t ht
      rw [ht v]
      simp only [neg_mul,neg_neg]
      congr 1
      apply integral_congr_ae
      filter_upwards [hvg] with x hx
      rw [hx]
    exact hleft.trans ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_identity hb hw hE psi hpsi hcpsi hspsi
      phi hphi hcphi hsphi).trans hright.symm)
  obtain ⟨P, ⟨hP, _hpair, hder, henergy⟩, _huniq⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hwLp hd hH hweak
  refine ⟨P, w, d, hwLp, hd, hder, ?_, hg, hdphys, henergy⟩
  filter_upwards [hP, hu] with t ht hu0
  filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t), hu0] with x hx hu1
  rw [← ht, hx, hu1]

end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.Capacity
open Wiener.Evolution


/-- The null-rigidity construction supplies its own zero-trace energy profile,
physical flux derivative, and closed L² path on the original inner cylinder. -/
private theorem null_rigidity_energy_path_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (xlo xhi ylo yhi : PParabolic.Space n) (t0 s T b : ℝ)
    (hyy : ∀ i, ylo i < yhi i)
    (hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox xlo xhi)
    (ht0s : t0 < s) (hsT : s < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 T)), v z = 0) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ V ∧ V ⊆ U ∧
      ∃ (c : ℝ) (h W : PParabolic.Space n × ℝ → ℝ),
        b < c ∧
        (∃ (hsc : s < c) (hne : (PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c).Nonempty)
          (hlower : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c))
          (seq : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c)) ∧
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) (seq k) ∧
            ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c,
              seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant ylo yhi s c hyy hsc hne v hlower k ζ) ∧
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c,
            Monotone (fun k => seq k z) ∧ (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
        PParabolic.IsSuperparabolic p V (fun z => (W z : EReal)) ∧
        (∃ N : ℝ, ∀ z ∈ V, |W z| ≤ N) ∧
        (∀ z ∈ V, W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo s T),
          W z = (PParabolic.Analysis.Comparison.spatialBox ylo yhi).indicator (fun x => h (x,z.2)) z.1) ∧
        PParabolic.IsWeakSupersolution p V W ∧
        ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) h ∧
        (∃ N : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b, |h z| ≤ N) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b,
          W z = h z ∧ h z ≤ v z ∧ v z ≤ 0) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T h G ∧
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T h G ∧
        ∃ Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi),
          MemLp Q p.q (volume.restrict (Ioo s T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s T),
            ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => h (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s T),
            ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => G (x,t)) ∧
        ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T)
          (w : PParabolic.FunctionSpaces.Evolution.Time s T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi)
            ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).isBounded.subset subset_closure))
          (d : PParabolic.FunctionSpaces.Evolution.Time s T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi)
            ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).isBounded.subset subset_closure)),
          MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s T) ∧ MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s T) ∧
          PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi)
            ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).isBounded.subset subset_closure)
            (by have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
                have hd1 : 0 < (n : ℝ) + 1 := by linarith
                have hd2 : 0 < (n : ℝ) + 2 := by linarith
                have hf : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
                  apply (div_lt_div_iff₀ hd2 hd1).2
                  nlinarith
                rcases hp with ⟨hpl, _⟩ | hph
                · exact hf.trans hpl
                · have hlt : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
                    apply (div_lt_iff₀ hd2).2
                    nlinarith
                  exact hlt.trans hph) P d ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s T,
            (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => h (x,t.val)) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s T,
            ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => G (x,t.val)) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi)
              ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).isBounded.subset subset_closure),
            d t z = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (z.gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi))) ∧
          ∀ q r : PParabolic.FunctionSpaces.Evolution.ClosedTime s T, q.val ≤ r.val →
            (1/2 : ℝ) * ‖P r‖^2 - (1/2 : ℝ) * ‖P q‖^2 =
              ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure q r := by
  classical
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hd1 : 0 < (n : ℝ) + 1 := by linarith
  have hd2 : 0 < (n : ℝ) + 2 := by linarith
  have hf : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
    apply (div_lt_div_iff₀ hd2 hd1).2
    nlinarith
  have hpcrit : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    rcases hp with ⟨hpl, _⟩ | hph
    · exact hf.trans hpl
    · have hlt : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ hd2).2
        nlinarith
      exact hlt.trans hph
  obtain ⟨V, hVopen, hVbounded, hOV, hVU, c, h, W, hbc, hpin,
    hWsuper, hWbound, hWsource, hWweak, hhC, hhP, hpatch, G, hEG, hsol,
    Q, hQ, hQvalue, hQgradient⟩ := null_rigidity_zeroTrace_source hn p hp U hU
      xlo xhi ylo yhi t0 s T b hyy hB' ht0s hsT hTb hOU v hv M hbound hnonpos hzero
  have hsb : s < b := hsT.trans hTb
  have hQV : closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b) ⊆ V := by
    apply Set.Subset.trans _ hOV
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure ylo yhi hsb,
      PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi (ht0s.trans hsb)]
    exact prod_mono (hB'.trans subset_closure) (Icc_subset_Icc ht0s.le le_rfl)
  obtain ⟨N, hN⟩ := hWbound
  have hhbound : ∀ q ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b, |h q| ≤ |N| := by
    intro q hq
    rw [← (hpatch q hq).1]
    exact (hN q (hQV (subset_closure hq))).trans (le_abs_self N)
  have hrawbound : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T,
      |h q| ≤ |N| := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi).prod isOpen_Ioo).measurableSet]
      with q hq
    exact hhbound q ⟨hq.1, hq.2.1, hq.2.2.trans hTb⟩
  have hzero' : ∀ᵐ z ∂(volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo s T)), v z = 0 :=
    hzero.filter_mono (ae_mono (Measure.restrict_mono
      (prod_mono Subset.rfl (Ioo_subset_Ioo ht0s.le le_rfl)) le_rfl))
  have hzeroExtension : ∀ᵐ z ∂volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo s T),
      W z = (PParabolic.Analysis.Comparison.spatialBox ylo yhi).indicator (fun x => h (x,z.2)) z.1 := by
    filter_upwards [hzero', ae_restrict_mem
      ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen xlo xhi).prod isOpen_Ioo).measurableSet] with q hq hqbox
    by_cases hx : q.1 ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi
    · rw [indicator_of_mem hx]
      exact (hpatch q ⟨hx,hqbox.2.1,hqbox.2.2.trans hTb⟩).1
    · have hqV : q ∈ V := hOV (subset_closure
        ⟨hqbox.1, ht0s.trans hqbox.2.1, hqbox.2.2.trans hTb⟩)
      have hnq : q ∉ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b := fun hq' => hx hq'.1
      rw [indicator_of_notMem hx, hWsource q hqV]
      simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, if_neg hnq] using hq
  obtain ⟨P, w, d, hw, hd, hder, hPath, hgrad, hdual, henergy⟩ :=
    LocalEnergy.Weak.Trace.zeroTrace_solution_energy_path hn p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi).isBounded.subset subset_closure)
      hpcrit hsT h G hsol hEG Q hQ hQvalue hQgradient |N| (abs_nonneg _) hrawbound
  exact ⟨V, hVopen, hVbounded, hOV, hVU, c, h, W, hbc, hpin, hWsuper,
    ⟨N,hN⟩, hWsource, hzeroExtension, hWweak, hhC, hhP, ⟨|N|,hhbound⟩, hpatch, G, hEG,
    hsol, Q, hQ, hQvalue, hQgradient, P, w, d, hw, hd, hder, hPath, hgrad, hdual, henergy⟩

end Wiener.Capacity

namespace Wiener.Comparison
open Wiener.LocalEnergy.Weak

private theorem ae_nonpos_of_time_distribution_zero_strip {a b s : ℝ} (has : a < s)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b)))
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0)
    (hdis : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
      -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ 0 := by
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hF,ae_restrict_mem measurableSet_Ioo] with τ hlim hτ
  apply le_of_tendsto hlim
  let k := min (τ-a) (min (b-τ) ((s-a)/2))
  have hk : 0 < k := lt_min (sub_pos.mpr hτ.1) (lt_min (sub_pos.mpr hτ.2) (half_pos (sub_pos.mpr has)))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < k :=
    (eventually_lt_nhds hk).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hεk
  have heτ : ε < τ-a := hεk.trans_le (min_le_left _ _)
  have heb : ε < b-τ := hεk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hes : ε < (s-a)/2 := hεk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgap : a+ε ≤ τ := by linarith only [heτ]
  have hupper : τ+ε < b := by linarith only [heb]
  obtain ⟨_hρ,hcρ,hsρ,hρ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hε hgap hupper
  have hd := hdis (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε) hcρ hsρ hρ01
  have hsplit := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (τ := τ) hε hF).2.2
  have hb0 : (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hzero] with t ht hz
    by_cases hK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
    · rw [hK,mul_zero]
      rfl
    · have hsupport := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hK
      have hts : t < s := by linarith only [hsupport.1,hes]
      rw [hz hts,zero_mul]
      rfl
  rw [hb0] at hsplit
  linarith only [hd,hsplit]




/-- A weak supersolution which vanishes on a full preceding time strip and
outside a compact interior set is nonnegative in that set. -/
private theorem weak_supersolution_nonneg_of_zero_collars {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (w : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.IsWeakSupersolution p U w)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a s b : ℝ) (has : a < s) (hsb : s < b)
    (hQ : closure D ×ˢ Icc a b ⊆ U)
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hcollar : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, y.1 ∉ K → w y = 0)
    (hbottom : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, y.2 < s → w y = 0) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, y.1 ∈ K → 0 ≤ w y := by
  classical
  have hab := has.trans hsb
  have hbD : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  obtain ⟨G,hG,_⟩ := hw.2
  have hE := hG.2 D hD a b hab (hcl.symm ▸ hcD.prod isCompact_Icc) (hcl ▸ hQ)
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hD hKD
  have hχone (x : PParabolic.Space n) (hx : x ∈ K) : χ x = 1 :=
    hχ1.self_of_nhdsSet x hx
  have hχgrad (x : PParabolic.Space n) (hx : x ∈ K) : PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := hχ1.filter_mono (nhds_le_nhdsSet hx)
    have hd : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
    apply PiLp.ext
    intro i
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [hd,zero_apply]
  let f : PParabolic.Space n × ℝ → ℝ := fun y => χ y.1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)
  let F : ℝ → ℝ := fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hEi : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)) μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hE.value_memLp 0 1 zero_le_one
  have hfi : Integrable f μ := hEi.bdd_mul
    ((hχ.continuous.comp continuous_fst).aestronglyMeasurable)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hχ01 y.1).1]
      exact (hχ01 y.1).2)
  have hFi : Integrable F (volume.restrict (Ioo a b)) := hfi.integral_prod_right
  have hF0 : ∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0 := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbottom] with t ht hts
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with x hx
    change χ x * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w (x,t)) = 0
    rw [hx hts,sub_self,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one le_rfl,mul_zero]
  have hzero : PParabolic.IsWeakSubsolution p U (fun _ => (0 : ℝ)) := by
    obtain ⟨hl,H,hH,he⟩ := (PParabolic.Equation.Internal.Comparison.constant_parabolic p U 0).2
    exact ⟨hl,H,hH,fun φ _ => (he φ).le⟩
  have hFd : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
      -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0 := by
    intro ρ hρ hcρ hsρ hρ01
    let η := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ ρ
    have hη := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hχ hρ
    have hcη := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcχ hcρ
    have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := fun y hy =>
      ⟨hsχ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).1,hsρ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩
    have hη01 (y : PParabolic.Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
      ⟨mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1,
        (mul_le_of_le_one_right (hχ01 y.1).1 (hρ01 y.2).2).trans (hχ01 y.1).2⟩
    obtain ⟨D0,_hD0,_hc0,hD0D,α,c,haα,_hαc,hcb,hs0⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab hcη hsη
    have hsηc : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c := by
      intro y hy
      obtain ⟨hyD,hya,hyc⟩ := hs0 hy
      exact ⟨hD0D (subset_closure hyD),haα.trans hya,hyc⟩
    obtain ⟨Gu,Gv,_hGu,_hGv,hri,_hNi,hres⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_nonenergy_distribution p hzero hw D hD hcD a b hab hQ
        1 zero_lt_one c hcb η (hη.of_le (by simp)) hcη hsηc hη01
    have hcross : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 ((fun _ => (0 : ℝ)) y-w y)*
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hcollar] with y hy
      change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (0-w y) *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = 0
      by_cases hyK : y.1 ∈ K
      · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχ hρ,hχgrad y.1 hyK,smul_zero,inner_zero_right,mul_zero]
      · simp [hy hyK,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart]
    change -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) +
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (0-w y)*inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) ≤ 0 at hres
    rw [hcross,add_zero] at hres
    have he (y : PParabolic.Space n × ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y =
        χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)*deriv ρ y.2 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hχ hρ]
      ring
    have hri' : Integrable (fun y => χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)*deriv ρ y.2) μ :=
      hri.congr (Eventually.of_forall he)
    have hfub : (∫ y, χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)*deriv ρ y.2 ∂μ) =
        ∫ t in Ioo a b, F t*deriv ρ t := by
      change (∫ y, χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y)*deriv ρ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod_symm _ hri']
      apply integral_congr_ae
      exact Eventually.of_forall fun t => integral_mul_const (deriv ρ t) (fun x => f (x,t))
    rw [integral_congr_ae (Eventually.of_forall he),hfub] at hres
    exact hres
  have hFnp := ae_nonpos_of_time_distribution_zero_strip has hFi hF0 hFd
  have hmass : (∫ y, f y ∂μ) ≤ 0 := by
    change (∫ y, f y ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) ≤ 0
    rw [integral_prod_symm _ hfi]
    exact integral_nonpos_of_ae hFnp
  have hf0 (y : PParabolic.Space n × ℝ) : 0 ≤ f y :=
    mul_nonneg (hχ01 y.1).1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)
  have hmass0 : (∫ y, f y ∂μ) = 0 := le_antisymm hmass (integral_nonneg hf0)
  have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp hmass0
  filter_upwards [hae] with y hy hyK
  by_contra hn
  have hpos : 0 < 0-w y := by linarith
  change χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (0-w y) = 0 at hy
  rw [hχone y.1 hyK,one_mul] at hy
  exact (PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one hpos).ne' hy

end Wiener.Comparison

namespace Wiener.Capacity
open Wiener.Evolution


/-- The original null-rigidity data force pointwise zero on the selected
inner cylinder, including the terminal time. -/
private theorem null_rigidity_inner_pointwise_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (xlo xhi ylo yhi : PParabolic.Space n) (t0 s T b : ℝ)
    (hyy : ∀ i, ylo i < yhi i)
    (hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox xlo xhi)
    (ht0s : t0 < s) (hsT : s < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 T)), v z = 0) :
    ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi, ∀ t ∈ Ioc s T, v (x,t) = 0 := by
  classical
  let B := PParabolic.Analysis.Comparison.spatialBox xlo xhi
  let B' := PParabolic.Analysis.Comparison.spatialBox ylo yhi
  let K := closure B'
  have htb : t0 < b := ht0s.trans (hsT.trans hTb)
  obtain ⟨V, hVopen, _hVbounded, hOV, _hVU, c, h, W, _hbc, _hpin,
    _hWsuper, _hWbound, hWsource, hWweak, hhC, _hhP, hpatch, _G, _hEG, _hsol,
    _Q, _hQ, _hQvalue, _hQgradient⟩ := null_rigidity_zeroTrace_source hn p hp U hU
      xlo xhi ylo yhi t0 s T b hyy hB' ht0s hsT hTb hOU v hv M hbound hnonpos hzero
  have hB : IsOpen B := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen xlo xhi
  have hBopen : IsOpen B' := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi
  have hK : IsCompact K := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi
  have hclB : IsCompact (closure B) := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact xlo xhi
  have hQ : closure B ×ˢ Icc t0 T ⊆ V := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi htb] at hOV
    exact (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hTb.le)).trans hOV
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T =
      volume.restrict (B ×ˢ Ioo t0 T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hzeroμ : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T, v q = 0 := by
    rw [hμ]
    exact hzero
  have hcollar : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T,
      q.1 ∉ K → W q = 0 := by
    rw [hμ] at hzeroμ ⊢
    filter_upwards [hzeroμ, ae_restrict_mem (hB.prod isOpen_Ioo).measurableSet]
      with q hz hq hqK
    have hqV : q ∈ V := hQ ⟨subset_closure hq.1,hq.2.1.le,hq.2.2.le⟩
    have hnq : q ∉ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b := fun hh => hqK (subset_closure hh.1)
    rw [hWsource q hqV]
    simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, if_neg hnq] using hz
  have hbottom : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T,
      q.2 < s → W q = 0 := by
    rw [hμ] at hzeroμ ⊢
    filter_upwards [hzeroμ, ae_restrict_mem (hB.prod isOpen_Ioo).measurableSet]
      with q hz hq hqs
    have hqV : q ∈ V := hQ ⟨subset_closure hq.1,hq.2.1.le,hq.2.2.le⟩
    have hnq : q ∉ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b := fun hh => (not_le_of_gt hqs) hh.2.1.le
    rw [hWsource q hqV]
    simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, if_neg hnq] using hz
  have hnonneg := Comparison.weak_supersolution_nonneg_of_zero_collars p V hVopen W hWweak
    B hB hclB t0 s T ht0s hsT hQ K hK hB' hcollar hbottom
  have hmeas : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hB')
      (fun _ ht => ⟨ht0s.trans ht.1, ht.2⟩)
  have hnonneg' := ae_mono hmeas hnonneg
  have hAE : h =ᵐ[volume.restrict (B' ×ˢ Ioo s T)] (fun _ => (0 : ℝ)) := by
    have hmeas' : volume.restrict (B' ×ˢ Ioo s T) =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeas']
    have hmem : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T,
        q ∈ B' ×ˢ Ioo s T := by
      rw [← hmeas']
      exact ae_restrict_mem (hBopen.prod isOpen_Ioo).measurableSet
    filter_upwards [hnonneg', hmem] with q hq hqmem
    have hpq := hpatch q ⟨hqmem.1,hqmem.2.1,hqmem.2.2.trans hTb⟩
    have hn := hq (subset_closure hqmem.1)
    change h q = 0
    rw [← hpq.1] at *
    exact le_antisymm (hpq.2.1.trans hpq.2.2) hn
  have hopen : IsOpen (B' ×ˢ Ioo s T) := hBopen.prod isOpen_Ioo
  have hsubset : B' ×ˢ Ioo s T ⊆ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b := by
    intro q hq
    exact ⟨hq.1,hq.2.1,hq.2.2.trans hTb⟩
  have hpoint : EqOn h (fun _ => (0 : ℝ)) (B' ×ˢ Ioo s T) :=
    Measure.eqOn_open_of_ae_eq hAE hopen (hhC.mono hsubset) continuousOn_const
  intro x hx t ht
  have hq : (x,t) ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b :=
    ⟨hx,ht.1,ht.2.trans_lt hTb⟩
  have hcl : (x,t) ∈ closure (B' ×ˢ Ioo s T) := by
    rw [closure_prod_eq,closure_Ioo hsT.ne]
    exact ⟨subset_closure hx,ht.1.le,ht.2⟩
  let : NeBot (𝓝[B' ×ˢ Ioo s T] (x,t)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto h (𝓝[B' ×ˢ Ioo s T] (x,t)) (𝓝 (h (x,t))) :=
    (hhC (x,t) hq).mono hsubset
  have hzerotend : Tendsto h (𝓝[B' ×ˢ Ioo s T] (x,t)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq'
    exact (hpoint hq').symm
  have hh0 : h (x,t) = 0 := tendsto_nhds_unique htend hzerotend
  have hh := hpatch (x,t) hq
  exact le_antisymm hh.2.2 (hh0 ▸ hh.2.1)


/-- Null-set rigidity on the full original coordinate box, including its
terminal time. The original pointwise superparabolic function is retained. -/
theorem _root_.PParabolic.Perron.Internal.Legacy.Capacity.superparabolic_null_rigidity_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (lo hi : PParabolic.Space n) (a T b : ℝ) (_haT : a < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a T)), v z = 0) :
    ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a T, v z = 0 := by
  intro q hq
  let ylo : PParabolic.Space n := fun i => (lo i + q.1 i)/2
  let yhi : PParabolic.Space n := fun i => (q.1 i + hi i)/2
  let s : ℝ := (a + q.2)/2
  have hyy (i : Fin n) : ylo i < yhi i := by
    dsimp [ylo,yhi]
    linarith [(hq.1 i).1, (hq.1 i).2]
  have hx : q.1 ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi := by
    intro i
    dsimp [ylo,yhi]
    constructor <;> linarith [(hq.1 i).1,(hq.1 i).2]
  have hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi := by
    intro x hx' i
    have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds ylo yhi hx' i
    have hl : lo i < ylo i := by dsimp [ylo]; linarith [(hq.1 i).1]
    have hu : yhi i < hi i := by dsimp [yhi]; linarith [(hq.1 i).2]
    exact ⟨hl.trans_le hb.1, hb.2.trans_lt hu⟩
  have has : a < s := by dsimp [s]; linarith [hq.2.1]
  have hst : s < q.2 := by dsimp [s]; linarith [hq.2.1]
  have hsT : s < T := hst.trans_le hq.2.2
  have hval := Wiener.Capacity.null_rigidity_inner_pointwise_source hn p hp U hU lo hi ylo yhi
    a s T b hyy hB' has hsT hTb hOU v hv M hbound hnonpos hzero q.1 hx q.2 ⟨hst,hq.2.2⟩
  exact hval


/-- A centered coordinate cylinder whose closure stays inside a prescribed
space-time metric ball. -/
private theorem exists_centered_comparisonBox_closure_subset_ball {n : ℕ}
    (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (lo hi : PParabolic.Space n) (a b : ℝ),
      (∀ i, lo i < z.1 i ∧ z.1 i < hi i) ∧ a < z.2 ∧ z.2 < b ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) ⊆ Metric.ball z r := by
  let d : ℝ := r/4
  have hd : 0 < d := by dsimp [d]; positivity
  let lo : PParabolic.Space n := fun i => z.1 i-d
  let hi : PParabolic.Space n := fun i => z.1 i+d
  let a := z.2-d
  let b := z.2+d
  have hab : a < b := by dsimp [a,b]; linarith
  refine ⟨lo,hi,a,b,?_,by dsimp [a]; linarith,by dsimp [b]; linarith,?_⟩
  · intro i
    dsimp [lo,hi]
    constructor <;> linarith
  · rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hab]
    intro y hy
    have hyx := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds lo hi hy.1
    have hxnorm : ‖y.1-z.1‖ ≤ d := by
      apply (pi_norm_le_iff_of_nonneg hd.le).2
      intro i
      rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
      dsimp [lo,hi] at hyx
      have hh := hyx i
      constructor <;> linarith
    have htnorm : ‖y.2-z.2‖ ≤ d := by
      rw [Real.norm_eq_abs, abs_le]
      dsimp [a,b] at hy
      constructor <;> linarith [hy.2.1,hy.2.2]
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    have hmax : max ‖y.1-z.1‖ ‖y.2-z.2‖ ≤ d := max_le hxnorm htnorm
    have hdr : d < r := by dsimp [d]; linarith
    exact hmax.trans_lt hdr


/-- Real-valued lower semicontinuity follows from the literal extended-real
lower semicontinuity of its coercion. -/
theorem _root_.PParabolic.Perron.Internal.Capacity.real_lowerSemicontinuousOn_of_ereal {α : Type*} [TopologicalSpace α]
    (U : Set α) (f : α → ℝ)
    (hf : LowerSemicontinuousOn (fun x => (f x : EReal)) U) :
    LowerSemicontinuousOn f U := by
  intro x hx
  apply lowerSemicontinuousWithinAt_iff.mpr
  intro a ha
  have hh := (lowerSemicontinuousWithinAt_iff.mp (hf x hx)) (a : EReal)
    (EReal.coe_lt_coe_iff.mpr ha)
  exact hh.mono (fun y hy => EReal.coe_lt_coe_iff.mp hy)


/-- The epsilon step for bounded data: the source past essential lower limit
provides the backward box, and the actual truncated function satisfies the
null-rigidity hypotheses there. -/
private theorem bounded_superparabolic_canonical_epsilon_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (M : ℝ) (hM : ∀ y ∈ U, |u y| ≤ M)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ ell : ℝ,
      PParabolic.pastEssLiminf U u ⟨z,hz⟩ = (ell : EReal) ∧
      (u z : EReal) ≤ PParabolic.essLiminf U u ⟨z,hz⟩ ∧
      PParabolic.essLiminf U u ⟨z,hz⟩ ≤ (ell : EReal) ∧
      ∃ (lo hi : PParabolic.Space n) (a b : ℝ),
        (∀ i, lo i < z.1 i ∧ z.1 i < hi i) ∧ a < z.2 ∧ z.2 < b ∧
        closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) ⊆ U ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a z.2),
          ell-ε < u y) ∧
        PParabolic.IsSuperparabolic p U (fun y => ((min (u y) (ell-ε) - (ell-ε) : ℝ) : EReal)) ∧
        (∀ y, min (u y) (ell-ε) - (ell-ε) ≤ 0) ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a z.2),
          min (u y) (ell-ε) - (ell-ε) = 0) ∧
        min (u z) (ell-ε) - (ell-ε) = 0 ∧ ell-ε ≤ u z := by
  classical
  let zz : U := ⟨z,hz⟩
  have hreal := PParabolic.Perron.Internal.Capacity.real_lowerSemicontinuousOn_of_ereal U u hu.1
  obtain ⟨ell,hell,hlow,hup⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonical_easy_sandwich
    U hU u zz hreal ⟨univ,M,Filter.univ_mem,fun y hy => hM y hy.2⟩
  have hlt : ((ell-ε : ℝ) : EReal) < PParabolic.pastEssLiminf U u zz := by
    rw [hell]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  unfold PParabolic.pastEssLiminf at hlt
  obtain ⟨S, hS⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hSn, hSinf⟩ := lt_iSup_iff.mp hS
  have hPast : ∀ᵐ y ∂(volume.restrict U).restrict (S ∩ {y | y.2 < z.2}),
      ell-ε < u y := (ae_lt_of_lt_essInf hSinf).mono fun _ hy => EReal.coe_lt_coe_iff.mp hy
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (inter_mem hSn (hU.mem_nhds hz))
  obtain ⟨lo,hi,a,b,hcenter,haT,hTb,hbox⟩ :=
    exists_centered_comparisonBox_closure_subset_ball z hr
  have hOU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) ⊆ U :=
    hbox.trans (fun y hy => (hrS hy).2)
  let C := PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a z.2
  have hCcl : C ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) := by
    intro y hy
    apply subset_closure
    exact ⟨hy.1,hy.2.1,hy.2.2.trans hTb⟩
  have hCU : C ⊆ U := hCcl.trans hOU
  have hCS : C ⊆ S ∩ {y : PParabolic.Space n × ℝ | y.2 < z.2} := by
    intro y hy
    exact ⟨(hrS (hbox (hCcl hy))).1,hy.2.2⟩
  have hmeasure : volume.restrict C ≤ (volume.restrict U).restrict (S ∩ {y | y.2 < z.2}) := by
    rw [← Measure.restrict_restrict_of_subset hCU]
    exact Measure.restrict_mono hCS le_rfl
  have hAE : ∀ᵐ y ∂volume.restrict C, ell-ε < u y := ae_mono hmeasure hPast
  let c : ℝ := ell-ε
  let v : PParabolic.Space n × ℝ → ℝ := fun y => min (u y) c-c
  have hmin : PParabolic.IsSuperparabolic p U (fun y => ((min (u y) c : ℝ) : EReal)) := by
    have hh := hu.min (PParabolic.IsSuperparabolic.const p U hU c)
    convert hh using 1
    funext y
    by_cases hy : u y ≤ c
    · rw [min_eq_left hy, min_eq_left (EReal.coe_le_coe_iff.mpr hy)]
    · have hy' : c ≤ u y := le_of_not_ge hy
      rw [min_eq_right hy', min_eq_right (EReal.coe_le_coe_iff.mpr hy')]
  have hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)) := by
    simpa only [v,sub_eq_add_neg] using
      PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p U (fun y => min (u y) c) hmin (-c)
  have hnonpos (y : PParabolic.Space n × ℝ) : v y ≤ 0 := sub_nonpos.mpr (min_le_right _ _)
  have hM0 : 0 ≤ M := (abs_nonneg (u z)).trans (hM z hz)
  have hvbound (y : PParabolic.Space n × ℝ) (hy : y ∈ U) : |v y| ≤ M + |c| := by
    dsimp only [v]
    by_cases huc : u y ≤ c
    · rw [min_eq_left huc]
      exact (abs_sub (u y) c).trans (add_le_add (hM y hy) le_rfl)
    · rw [min_eq_right (le_of_not_ge huc),sub_self,abs_zero]
      exact add_nonneg hM0 (abs_nonneg _)
  have hvzero : ∀ᵐ y ∂volume.restrict C, v y = 0 := by
    filter_upwards [hAE] with y hy
    dsimp only [v,c]
    rw [min_eq_right hy.le,sub_self]
  have hpoint : v z = 0 := PParabolic.Perron.Internal.Legacy.Capacity.superparabolic_null_rigidity_source hn p hp U hU lo hi
    a z.2 b haT hTb hOU v hv (M+|c|) hvbound (fun y _ => hnonpos y) hvzero z
      ⟨hcenter,haT,le_rfl⟩
  have huc : c ≤ u z := by
    have he : min (u z) c = c := by dsimp [v] at hpoint; linarith
    exact min_eq_right_iff.mp he
  exact ⟨ell,hell,hlow,hup,lo,hi,a,b,hcenter,haT,hTb,hOU,hAE,hv,hnonpos,
    hvzero,hpoint,huc⟩


/-- The original locally bounded superparabolic function equals both its past
and full space-time essential lower limits at every point. -/
theorem _root_.PParabolic.Perron.Internal.Legacy.Capacity.bounded_superparabolic_pointwise_canonical_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ U, |u y| ≤ M) :
    ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ U),
      (u z : EReal) = PParabolic.pastEssLiminf U u ⟨z,hz⟩ ∧
      (u z : EReal) = PParabolic.essLiminf U u ⟨z,hz⟩ := by
  intro z hz
  obtain ⟨V,hV,hzV,_hVc,_hVU,hVsuper,⟨M,hM⟩,_hball,hcanon⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_bounded_superparabolic_restriction p U hU u hu hloc z hz
  obtain ⟨ell,hell,hlow,hup,_lo,_hi,_a,_b,_hc,_ha,_hb,_hbox,_hae,_hv,_hneg,_hvz,_heq,_hε⟩ :=
    Wiener.Capacity.bounded_superparabolic_canonical_epsilon_source hn p hp V hV u hVsuper M hM z hzV 1 zero_lt_one
  have hrev : ell ≤ u z := by
    by_contra hnle
    have hlt : u z < ell := lt_of_not_ge hnle
    let ε : ℝ := (ell-u z)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨ell',hell',_hlow',_hup',_lo',_hi',_a',_b',_hc',_ha',_hb',
      _hbox',_hae',_hv',_hneg',_hvz',_heq',hbound'⟩ :=
      Wiener.Capacity.bounded_superparabolic_canonical_epsilon_source hn p hp V hV u hVsuper M hM z hzV ε hε
    have hellEq : ell' = ell := EReal.coe_injective (hell'.symm.trans hell)
    rw [hellEq] at hbound'
    dsimp [ε] at hbound'
    linarith
  have hpast : (u z : EReal) = PParabolic.pastEssLiminf V u ⟨z,hzV⟩ := by
    rw [hell]
    apply le_antisymm (hlow.trans hup)
    exact EReal.coe_le_coe_iff.mpr hrev
  have hfull : (u z : EReal) = PParabolic.essLiminf V u ⟨z,hzV⟩ := by
    apply le_antisymm hlow
    rw [hell] at hpast
    exact hup.trans hpast.symm.le
  obtain ⟨hVfull,hVpast⟩ := hcanon hzV
  exact ⟨hpast.trans hVpast, hfull.trans hVfull⟩


/-- The zero collars identify both the homogeneous part and the original
superparabolic function on the inner cylinder. -/
private theorem lowerPoisson_zero_collars_pointwise {n : ℕ}
    (p : PParabolic.Exponent) (V : Set (PParabolic.Space n × ℝ)) (hVopen : IsOpen V)
    (xlo xhi ylo yhi : PParabolic.Space n) (t0 s T b : ℝ)
    (hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox xlo xhi)
    (ht0s : t0 < s) (hsT : s < T) (hTb : T < b)
    (hOV : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ V)
    (v h W : PParabolic.Space n × ℝ → ℝ)
    (hWsource : ∀ z ∈ V, W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z)
    (hWweak : PParabolic.IsWeakSupersolution p V W)
    (hhC : ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b))
    (hpatch : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b,
      W z = h z ∧ h z ≤ v z ∧ v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 T)), v z = 0) :
    ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi, ∀ t ∈ Ioc s T,
      h (x,t) = 0 ∧ v (x,t) = 0 := by
  classical
  let B := PParabolic.Analysis.Comparison.spatialBox xlo xhi
  let B' := PParabolic.Analysis.Comparison.spatialBox ylo yhi
  let K := closure B'
  have htb : t0 < b := ht0s.trans (hsT.trans hTb)
  have hB : IsOpen B := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen xlo xhi
  have hBopen : IsOpen B' := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi
  have hK : IsCompact K := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact ylo yhi
  have hclB : IsCompact (closure B) := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact xlo xhi
  have hQ : closure B ×ˢ Icc t0 T ⊆ V := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi htb] at hOV
    exact (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hTb.le)).trans hOV
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T =
      volume.restrict (B ×ˢ Ioo t0 T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hzeroμ : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T, v q = 0 := by
    rw [hμ]
    exact hzero
  have hcollar : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T,
      q.1 ∉ K → W q = 0 := by
    rw [hμ] at hzeroμ ⊢
    filter_upwards [hzeroμ, ae_restrict_mem (hB.prod isOpen_Ioo).measurableSet]
      with q hz hq hqK
    have hqV : q ∈ V := hQ ⟨subset_closure hq.1,hq.2.1.le,hq.2.2.le⟩
    have hnq : q ∉ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b := fun hh => hqK (subset_closure hh.1)
    rw [hWsource q hqV]
    simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, if_neg hnq] using hz
  have hbottom : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T,
      q.2 < s → W q = 0 := by
    rw [hμ] at hzeroμ ⊢
    filter_upwards [hzeroμ, ae_restrict_mem (hB.prod isOpen_Ioo).measurableSet]
      with q hz hq hqs
    have hqV : q ∈ V := hQ ⟨subset_closure hq.1,hq.2.1.le,hq.2.2.le⟩
    have hnq : q ∉ PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioc s b := fun hh => (not_le_of_gt hqs) hh.2.1.le
    rw [hWsource q hqV]
    simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, if_neg hnq] using hz
  have hnonneg := Comparison.weak_supersolution_nonneg_of_zero_collars p V hVopen W hWweak
    B hB hclB t0 s T ht0s hsT hQ K hK hB' hcollar hbottom
  have hmeas : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hB')
      (fun _ ht => ⟨ht0s.trans ht.1, ht.2⟩)
  have hnonneg' := ae_mono hmeas hnonneg
  have hAE : h =ᵐ[volume.restrict (B' ×ˢ Ioo s T)] (fun _ => (0 : ℝ)) := by
    have hmeas' : volume.restrict (B' ×ˢ Ioo s T) =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeas']
    have hmem : ∀ᵐ q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B' s T,
        q ∈ B' ×ˢ Ioo s T := by
      rw [← hmeas']
      exact ae_restrict_mem (hBopen.prod isOpen_Ioo).measurableSet
    filter_upwards [hnonneg', hmem] with q hq hqmem
    have hpq := hpatch q ⟨hqmem.1,hqmem.2.1,hqmem.2.2.trans hTb⟩
    have hn := hq (subset_closure hqmem.1)
    change h q = 0
    rw [← hpq.1] at *
    exact le_antisymm (hpq.2.1.trans hpq.2.2) hn
  have hopen : IsOpen (B' ×ˢ Ioo s T) := hBopen.prod isOpen_Ioo
  have hsubset : B' ×ˢ Ioo s T ⊆ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b := by
    intro q hq
    exact ⟨hq.1,hq.2.1,hq.2.2.trans hTb⟩
  have hpoint : EqOn h (fun _ => (0 : ℝ)) (B' ×ˢ Ioo s T) :=
    Measure.eqOn_open_of_ae_eq hAE hopen (hhC.mono hsubset) continuousOn_const
  intro x hx t ht
  have hq : (x,t) ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s b :=
    ⟨hx,ht.1,ht.2.trans_lt hTb⟩
  have hcl : (x,t) ∈ closure (B' ×ˢ Ioo s T) := by
    rw [closure_prod_eq,closure_Ioo hsT.ne]
    exact ⟨subset_closure hx,ht.1.le,ht.2⟩
  let : NeBot (𝓝[B' ×ˢ Ioo s T] (x,t)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto h (𝓝[B' ×ˢ Ioo s T] (x,t)) (𝓝 (h (x,t))) :=
    (hhC (x,t) hq).mono hsubset
  have hzerotend : Tendsto h (𝓝[B' ×ˢ Ioo s T] (x,t)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq'
    exact (hpoint hq').symm
  have hh0 : h (x,t) = 0 := tendsto_nhds_unique htend hzerotend
  have hh := hpatch (x,t) hq
  exact ⟨hh0, le_antisymm hh.2.2 (hh0 ▸ hh.2.1)⟩



/-- The initial trace and displayed homogeneous energy identity for the
actual lower-Poisson homogeneous part on the chosen inner cylinder. -/
private theorem null_rigidity_initial_trace_energy_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (xlo xhi ylo yhi : PParabolic.Space n) (t0 s T b : ℝ)
    (hyy : ∀ i, ylo i < yhi i)
    (hB' : closure (PParabolic.Analysis.Comparison.spatialBox ylo yhi) ⊆ PParabolic.Analysis.Comparison.spatialBox xlo xhi)
    (ht0s : t0 < s) (hsT : s < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict
      (PParabolic.Analysis.Comparison.spatialBox xlo xhi ×ˢ Ioo t0 T)), v z = 0) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox xlo xhi t0 b) ⊆ V ∧ V ⊆ U ∧
      ∃ (c : ℝ) (h W : PParabolic.Space n × ℝ → ℝ), b < c ∧
        (∃ (hsc : s < c) (hne : (PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c).Nonempty)
          (hlower : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c))
          (seq : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c)) ∧
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c) (seq k) ∧
            ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary ylo yhi s c,
              seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant ylo yhi s c hyy hsc hne v hlower k ζ) ∧
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox ylo yhi s c,
            Monotone (fun k => seq k z) ∧ (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
        (∀ z ∈ V, W z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch ylo yhi s b h v z) ∧
        (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox ylo yhi, ∀ t ∈ Ioc s T,
          h (x,t) = 0 ∧ v (x,t) = 0) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.spatialBox ylo yhi ×ˢ Ioo s T), h z = 0) ∧
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi))
          (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T h G ∧
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.Analysis.Comparison.spatialBox ylo yhi) s T h G ∧
          MemLp Q p.q (volume.restrict (Ioo s T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s T),
            ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => h (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s T),
            ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => G (x,t)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time s T,
            (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => h (x,t.val)) ∧
          ((P (PParabolic.FunctionSpaces.Evolution.terminalTime hsT) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)]
              fun x => h (x,T)) ∧
          P (PParabolic.FunctionSpaces.Evolution.initialTime hsT) = 0 ∧
          (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ PParabolic.Analysis.Comparison.spatialBox ylo yhi → (∀ x, 0 ≤ φ x) →
            0 ≤ ∫ x, (P (PParabolic.FunctionSpaces.Evolution.initialTime hsT) : PParabolic.Space n → ℝ) x * φ x
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox ylo yhi)) ∧
          ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime s T, r.val < T →
            (1/2 : ℝ) * ‖P r‖^2 +
              ∫ t in Ioo s r.val, ∫ x in PParabolic.Analysis.Comparison.spatialBox ylo yhi,
                ‖G (x,t)‖ ^ p.val = 0 := by
  classical
  let B' := PParabolic.Analysis.Comparison.spatialBox ylo yhi
  have hNullRigidityPackage :=
    null_rigidity_energy_path_source hn p hp U hU xlo xhi ylo yhi t0 s T b
      hyy hB' ht0s hsT hTb hOU v hv M hbound hnonpos hzero
  obtain ⟨V,hVopen,_hVbound,hOV,hVU,hNullRigidityAfterV⟩ := hNullRigidityPackage
  obtain ⟨c,h,W,hbc,hNullRigidityAfterC⟩ := hNullRigidityAfterV
  obtain ⟨hpin,_hWsuper,_hWbound,hWsource,_hext,hWweak,hhC,
    _hhP,_hhbound,hpatch,hNullRigidityAfterPatch⟩ := hNullRigidityAfterC
  obtain ⟨G,hEG,hsol,hNullRigidityAfterEnergy⟩ := hNullRigidityAfterPatch
  obtain ⟨Q,hQ,hQvalue,hQgradient,hNullRigidityAfterQ⟩ := hNullRigidityAfterEnergy
  obtain ⟨P,_w,_d,_hw,_hd,_hder,hPath,_hgrad,_hdual,_henergy⟩ := hNullRigidityAfterQ
  have hpoint := lowerPoisson_zero_collars_pointwise p V hVopen xlo xhi ylo yhi
    t0 s T b hB' ht0s hsT hTb hOV v h W hWsource hWweak hhC hpatch hzero
  have hhae : ∀ᵐ z ∂volume.restrict (B' ×ˢ Ioo s T), h z = 0 := by
    filter_upwards [ae_restrict_mem ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi).prod isOpen_Ioo).measurableSet]
      with z hz
    exact (hpoint z.1 hz.1 z.2 ⟨hz.2.1,hz.2.2.le⟩).1
  have hPae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s T, P.interior t = 0 := by
    filter_upwards [hPath] with t ht
    apply Lp.ext
    filter_upwards [ht, ae_restrict_mem (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi).measurableSet,
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B')] with x hx hxB hz
    rw [hx,(hpoint x hxB t.val ⟨t.property.1,t.property.2.le⟩).1,hz]
    rfl
  have hPzero : P = 0 := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hsT P (0 : PParabolic.FunctionSpaces.Evolution.HPath B' s T)
    filter_upwards [hPae] with t ht
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.zero_apply] using ht
  have hPinitial : P (PParabolic.FunctionSpaces.Evolution.initialTime hsT) = 0 := by rw [hPzero]; rfl
  have hPathAll (t : PParabolic.FunctionSpaces.Evolution.Time s T) : (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B']
      fun x => h (x,t.val) := by
    have hPt : P.interior t = 0 := by rw [hPzero]; rfl
    rw [hPt]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B'),
      ae_restrict_mem (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi).measurableSet] with x hx hxB
    rw [hx,(hpoint x hxB t.val ⟨t.property.1,t.property.2.le⟩).1]
    rfl
  have hPterminal : (P (PParabolic.FunctionSpaces.Evolution.terminalTime hsT) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B']
      fun x => h (x,T) := by
    have hPt : P (PParabolic.FunctionSpaces.Evolution.terminalTime hsT) = 0 := by rw [hPzero]; rfl
    rw [hPt]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B'),
      ae_restrict_mem (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi).measurableSet] with x hx hxB
    rw [hx,(hpoint x hxB T ⟨hsT,le_rfl⟩).1]
    rfl
  have hQzero : ∀ᵐ t ∂volume.restrict (Ioo s T), Q t = 0 := by
    filter_upwards [hQvalue, ae_restrict_mem measurableSet_Ioo] with t ht htI
    apply PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi)
    apply Lp.ext
    filter_upwards [ht, ae_restrict_mem (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen ylo yhi).measurableSet,
      Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B')] with x hx hxB hz
    change (Q t).val.fst x = (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B')) x
    rw [hx,(hpoint x hxB t ⟨htI.1,htI.2.le⟩).1,hz]
    rfl
  have hGzero : ∀ᵐ t ∂volume.restrict (Ioo s T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B', G (x,t) = 0 := by
    filter_upwards [hQzero,hQgradient] with t ht hgt
    rw [ht] at hgt
    change (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B')) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B']
      (fun x => G (x,t)) at hgt
    filter_upwards [hgt,Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B')] with x hx h0
    exact hx.symm.trans h0
  have henergy (r : PParabolic.FunctionSpaces.Evolution.ClosedTime s T) :
      (∫ t in Ioo s r.val, ∫ x in B', ‖G (x,t)‖ ^ p.val) = 0 := by
    apply integral_eq_zero_of_ae
    have hr := hGzero.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo le_rfl r.property.2) le_rfl))
    filter_upwards [hr] with t ht
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with x hx
    change ‖G (x,t)‖ ^ p.val = 0
    rw [hx,norm_zero,Real.zero_rpow p.pos.ne']
  refine ⟨V,hVopen,hOV,hVU,c,h,W,hbc,hpin,hWsource,hpoint,hhae,G,Q,P,hEG,hsol,hQ,hQvalue,
    hQgradient,hPathAll,hPterminal,hPinitial,?_,?_⟩
  · intro φ _hφ _hcφ _hsφ _hφ0
    have hi : (∫ x, (P (PParabolic.FunctionSpaces.Evolution.initialTime hsT) : PParabolic.Space n → ℝ) x * φ x ∂PParabolic.FunctionSpaces.spatialMeasure B') = 0 := by
      apply integral_eq_zero_of_ae
      rw [hPinitial]
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B')] with x hx
      change (0 : Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B')) x * φ x = 0
      rw [hx]
      simp only [Pi.zero_apply,zero_mul]
    exact le_of_eq hi.symm
  · intro r _hr
    rw [henergy r,hPzero]
    simp only [ContinuousMap.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]

end Wiener.Capacity
end
