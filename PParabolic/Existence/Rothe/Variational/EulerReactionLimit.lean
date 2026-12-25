/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerCompactLimits
public import PParabolic.Existence.Reaction.ReactionAverageLimit
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Reaction averages, finite equations, and convergence limits for Euler arrays. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution
open Classical

/-- Extend a convergent sequence to every mesh index by placing its limit at
missing indices. The inverse on the range is unique. -/
private def fillMeshGaps {X : Type*} (σ : ℕ → ℕ) (zj : ℕ → X → ℝ)
    (z : X → ℝ) (k : ℕ) : X → ℝ :=
  if h : ∃ i, σ i = k then zj (Nat.find h) else z

private theorem fillMeshGaps_apply {X : Type*} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (zj : ℕ → X → ℝ) (z : X → ℝ) (j : ℕ) :
    fillMeshGaps σ zj z (σ j) = zj j := by
  unfold fillMeshGaps
  rw [dif_pos ⟨j, rfl⟩]
  congr 1
  exact hσ.injective (Nat.find_spec (show ∃ i, σ i = σ j from ⟨j, rfl⟩))

private theorem tendstoInMeasure_fillMeshGaps
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {zj : ℕ → X → ℝ} {z : X → ℝ}
    (hz : TendstoInMeasure μ zj atTop z) :
    TendstoInMeasure μ (fillMeshGaps σ zj z) atTop z := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have ht := tendstoInMeasure_iff_measureReal_norm.mp hz ε hε
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.eventually (Metric.ball_mem_nhds 0 hδ))
  filter_upwards [eventually_ge_atTop (σ J)] with k hk
  by_cases h : ∃ i, σ i = k
  · have hindex : J ≤ Nat.find h := hσ.le_iff_le.mp (hk.trans_eq (Nat.find_spec h).symm)
    simpa only [fillMeshGaps, dif_pos h] using hJ (Nat.find h) hindex
  · have hempty : {x : X | ε ≤ ‖z x - z x‖} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, sub_self, norm_zero, not_le.mpr hε, mem_empty_iff_false]
    simp only [fillMeshGaps, dif_neg h, hempty, measureReal_empty, dist_self, hδ]

/-- Assuming `hg` is a bounded nonincreasing reaction, `hσ` is strictly
increasing, and `hzj`, `hzm`, and `hz` give the measurable states and their
convergence in measure, the time-cell averages converge along that subsequence
in the stated Lᵖ norm to the average of the limit profile. -/
private theorem IsBoundedNonincreasingReaction.tendsto_eLpNorm_frozenTimeAverage_subsequence
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (hb : Bornology.IsBounded D)
    (hbt : b < T) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {zj : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hzm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hz : TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) zj atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos (σ j)) g (zj j) y - g y.1 y.2 (z y))
      (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hm (k : ℕ) : AEStronglyMeasurable (fillMeshGaps σ zj z k) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold fillMeshGaps
    split
    · exact hzj _
    · exact hzm
  have ht := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.tendsto_eLpNorm_frozenTimeAverage (hg := hg) hb hbt hm hzm
    (tendstoInMeasure_fillMeshGaps hσ hz) hq)
  simpa only [Function.comp_def, fillMeshGaps_apply hσ] using ht.comp hσ.tendsto_atTop

variable {n : ℕ} {hn : 2 ≤ n} {D : Set (PParabolic.Space n)} {p : PParabolic.Exponent}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}

/-- Original cell reaction at the original next H knot, on the original cell. -/
def _root_.PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (u : Fin (N + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt hN g (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN y.2) y.1
    (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN y.2).succ y.1)

/-- Outer-state time-cell averaging agrees pointwise with the original H-knot
reaction. This identity uses the actual Euler step profile. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.frozenTimeAverage_eulerHStepProductProfile (hbt : b < T)
    {N : ℕ} (hN : 0 < N) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (u : Fin (N + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN g (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hN u) =
      PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt hN g u := by
  funext y
  exact PParabolic.Existence.Internal.Evolution.frozenTimeAverage_eq_cellReaction hbt hN g _ y

/-- Assuming `huw` identifies the Euler values with the Dirichlet values, the
V scalar and the original H knot give the same cell reaction for every mesh,
cell, and outer time on one common product almost-everywhere set. -/
private theorem ae_all_frozenTimeAverage_eq_eulerReactionStepProductProfile
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (huw : ∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
      PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g
        (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) y =
          PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) y := by
  have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ j, ∀ k : Fin (j + 1),
      (w j k).scalarLp x = u j k.succ x := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    rw [huw j k]
    exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w j k)).symm
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).ae hs] with y hy
  intro j
  rw [← PParabolic.Existence.Internal.Evolution.frozenTimeAverage_eulerHStepProductProfile]
  unfold PParabolic.Equation.Internal.Evolution.frozenTimeAverage
  rw [show PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j) y =
      PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos j) (u j) y from hy j _]

/-- Assuming `hg` gives a bounded nonincreasing reaction, `huw` identifies the
Euler and Dirichlet values, and `hconv` gives convergence in measure along the
strictly increasing subsequence `hσ`, the cell reactions have the stated Lᵖ
membership and strong convergence. -/
private theorem euler_reaction_convergence
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (huw : ∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (U : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hconv : TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      (fun j => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (σ j)) (w (σ j)))
      atTop (fun y => U y)) :
    AEStronglyMeasurable (fun y => g y.1 y.2 (U y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∀ q : ℝ≥0∞, MemLp (fun y => g y.1 y.2 (U y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
    (∀ j q, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
      q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
    (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (σ j)) g (u (σ j)) y -
        g y.1 y.2 (U y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0)) := by
  have heq := ae_all_frozenTimeAverage_eq_eulerReactionStepProductProfile hp hbt g u w huw
  have hmem (j : ℕ) (q : ℝ≥0∞) : MemLp
      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
      q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.frozenTimeAverage_memLp (hg := hg) hb hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)).aestronglyMeasurable q)).ae_eq
        (heq.mono fun _ hy => hy j)
  refine ⟨hg.1.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable,
    fun q => (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb (Lp.memLp U).aestronglyMeasurable q), hmem, ?_⟩
  intro q hq
  have ht := (Wiener.Evolution.IsBoundedNonincreasingReaction.tendsto_eLpNorm_frozenTimeAverage_subsequence (hg := hg) hb hbt hσ
    (fun j => (PParabolic.Existence.Internal.Evolution.memLp_dirichletScalarStepProductProfile hbt (Nat.succ_pos (σ j))
      (w (σ j))).aestronglyMeasurable) (Lp.memLp U).aestronglyMeasurable hconv hq)
  have he (j : ℕ) : eLpNorm (fun y =>
      PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (σ j)) g (u (σ j)) y -
        g y.1 y.2 (U y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      eLpNorm (fun y => PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos (σ j)) g
        (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (σ j)) (w (σ j))) y -
        g y.1 y.2 (U y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply eLpNorm_congr_ae
    filter_upwards [heq] with y hy
    rw [hy (σ j)]
  simpa only [he] using ht

/-- Strong convergence in the Lp seminorm implies convergence of the
corresponding Lp classes. -/
private theorem tendsto_toLp_of_eLpNorm_sub
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (r : PParabolic.Exponent)
    {f : ℕ → X → ℝ} {a : X → ℝ} (hf : ∀ j, MemLp (f j) r.q μ)
    (ha : MemLp a r.q μ)
    (h : Tendsto (fun j => eLpNorm (fun x => f j x - a x) r.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (ha.toLp a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (j : ℕ) : ‖(hf j).toLp (f j) - ha.toLp a‖ =
      (eLpNorm (fun x => f j x - a x) r.q μ).toReal := by
    rw [← MemLp.toLp_sub (hf j) ha, Lp.norm_toLp]
    rfl
  simpa only [he, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Assuming the array compatibility `huw` and finite Euler equations `heq`,
the physical equation and local integrability hold for the same arrays at every
time and for every original V test. -/
private theorem euler_reaction_finite_equation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (huw : ∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp))
    (heq : ∀ j k v, d j k v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (∫ τ, g x τ (u j k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.succ)) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    ∀ j t, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ
        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
        (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Integrable (fun x => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)
        (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t v +
        (∫ x, inner ℝ (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) (x, t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  intro j t v
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t
  have hi := PParabolic.FunctionSpaces.DirichletSpace.integrable_reaction_pairing hn ho hb p hp
    ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt (Nat.succ_pos j) k)) (w j k) v
  rw [← huw j k] at hi
  refine ⟨PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing hn ho hb p (w j k) v, hi, ?_⟩
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile, PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile,
    PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile,
    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile, PParabolic.Existence.Internal.Evolution.uniformCellReaction_eq] using heq j k v


/-- Assuming `hg` gives a bounded nonincreasing reaction, there are finite
Euler chains on each uniform mesh with the stated bounds and equations. Their
affine and step profiles have the displayed limits and compactness properties
along a common strictly increasing subsequence, and the cell reactions
converge strongly for every finite exponent. The conclusion does not assert an
evolution equation for the limit. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_euler_common_reaction_limits
    (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (
    let h := fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)
    let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
    let Bδ := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
    let Hbar := fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j)
    let dstep := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j)
    let Hgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - Hbar j t
    let Dgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (Hgap j t)
    (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => h j * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ≤ ‖q₀‖ + 1) ∧
    (∀ j, h j * ‖v₀ j‖ ^ p.val ≤ Binit) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (h j) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp))
      (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (h j) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (h j)⁻¹ * inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j k v, d j k v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (∫ τ, g x τ (u j k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.succ)) / h j * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vbar j t)) hp) = Hbar j t) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) t)) hp) = Uhat j t) ∧
    (∀ j, Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) ∧
    Tendsto (fun j => Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) atTop (𝓝 q₀) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (dstep j)) ∧
    (∀ j (r : ℝ≥0∞), MemLp (Hbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (dstep j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vhat j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Hgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (Dgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ j t, ‖dstep j t‖ ≤ ‖Vbar j t‖ ^ (p.val - 1) + C₁ * |M|) ∧
    (∀ j k, ‖u j k‖ ^ 2 ≤ E) ∧
    (∀ j t, ‖Hbar j t‖ ^ 2 ≤ E) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Uhat j t‖ ^ 2 ≤ E) ∧
    (∀ j, (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ E) ∧
    (∀ j, (∫ t, ‖Vbar j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ E) ∧
    (∀ j, (∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ Bδ) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)) ∧
    (∀ j t, ‖Hgap j t‖ ≤
      ‖u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ -
        u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc‖) ∧
    (∀ j t, Dgap j t =
      (-(1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc).val) / h j) * h j) • dstep j t) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      h j * ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ h j * E) ∧
    Tendsto (fun j => ∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (h j) ^ p.conjugate * ∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (h j) ^ p.conjugate * Bδ) ∧
    Tendsto (fun j => ∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0)
    ) ∧
    ∃ A B K : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Ubar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ)
    let UhatLp := fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).toLp (Uhat j)
    let UbarLp := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
      (fun k => u j k.succ) p.q).toLp (Ubar j)
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ *
      inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vhat j t)) hp) = Uhat j t) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) ∧
    (∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^
      p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) ∧
    (∀ j t, ‖Uhat j t‖ ≤ K) ∧
    TotallyBounded (range UhatLp) ∧
    (∀ r : ℝ, 1 ≤ r → Tendsto (fun j => eLpNorm (fun t => Uhat j t - Ubar j t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) ∧
    ∃ U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (UhatLp ∘ φ) atTop (𝓝 U) ∧
      Tendsto (UbarLp ∘ φ) atTop (𝓝 U) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K) ∧
      ∃ z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z = U ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (w (φ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
            atTop (𝓝 (L z))) ∧
        ∃ hU2 : MemLp (fun t => U t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
          Tendsto (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) 2).toLp
            (Uhat (φ j))) atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (fun k => u (φ j) k.succ) 2).toLp (Ubar (φ j)))
            atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
              Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
            (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              G v (x, t) = (v t).gradientLp x) ∧
            (∀ j, G ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (w j) p.q).toLp
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j))) =
              (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j))) ∧
            (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
              Tendsto (fun j => L
                ((PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                  (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                atTop (𝓝 (L (G z)))) ∧
            ∃ F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
              (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
                Tendsto (fun j => L
                  ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                  atTop (𝓝 (L F))) ∧
              ∃ Ujoint : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = U t x) ∧
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = (z t).scalarLp x) ∧
                Tendsto (fun j =>
                  (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (φ j)) (u (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (φ j)) (u (φ j))))
                  atTop (𝓝 Ujoint) ∧
                ∃ hscalar : ∀ j, MemLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j))
                    2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                  Tendsto (fun j => (hscalar (φ j)).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))))
                    atTop (𝓝 Ujoint) ∧
                  TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
                    (fun j => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
                    atTop (fun y => Ujoint y) ∧
                  AEStronglyMeasurable (fun y => g y.1 y.2 (Ujoint y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
                  (∀ q : ℝ≥0∞, MemLp (fun y => g y.1 y.2 (Ujoint y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ j q, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                    q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm (fun y =>
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)) y -
                      g y.1 y.2 (Ujoint y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0)) ∧
                  (∀ r : PParabolic.Exponent, ∃ hR : MemLp (fun y => g y.1 y.2 (Ujoint y)) r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    ∃ hRs : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                      r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    Tendsto (fun j => (hRs (φ j)).toLp
                      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j))))
                      atTop (𝓝 (hR.toLp (fun y => g y.1 y.2 (Ujoint y))))) ∧
                  (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
                    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g
                      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) y =
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) y) ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                    Integrable (fun x => inner ℝ
                      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                      (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    Integrable (fun x => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)
                      (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t v +
                      (∫ x, inner ℝ (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                      ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) (x, t) *
                        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, hproducerTail1⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_common_limits hn ho hb p hp hDboundary b T hbt q₀ M g hg
  obtain ⟨v₀, u, w, d, hfamily, A, B, K, hproducerTail2⟩ := hproducerTail1
  obtain ⟨hA, hB, hK, hlimits⟩ := hproducerTail2
  dsimp only at hlimits
  obtain ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist, hJhat, hlimitsTail1⟩ := hlimits
  obtain ⟨hVhat, hD, hbound, ht, hgap, U, σ, hσ, hlimitsTail2⟩ := hlimitsTail1
  obtain ⟨hhat, hbar, hUbound, z, hJz, hJae, hweak, hU2, hlimitsTail3⟩ := hlimitsTail2
  obtain ⟨hhat2, hbar2, G, hGsec, hGstep, hgrad, F, hF, hlimitsTail4⟩ := hlimitsTail3
  obtain ⟨Ujoint, hUjoint, hUscalar, hHjoint, hscalar, hscalarlim, hmeasure⟩ := hlimitsTail4
  have huw : ∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) := fun j k => (hstep j k).1
  obtain ⟨hRm, hR, hRs, hRlim⟩ := Wiener.Evolution.euler_reaction_convergence hp hbt hg u w huw hσ Ujoint hmeasure
  have hfinite := hfamily
  dsimp only at hfinite
  obtain ⟨_, _, _, _, _, _, _, _, _, heq, _⟩ := hfinite
  have hphysical := Wiener.Evolution.euler_reaction_finite_equation hp hbt hg u w d huw heq
  refine ⟨C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit, v₀, u, w, d,
    hfamily, A, B, K, hA, hB, hK, ?_⟩
  dsimp only
  refine ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist, hJhat,
    hVhat, hD, hbound, ht, hgap, U, σ, hσ, hhat, hbar, hUbound,
    z, hJz, hJae, hweak, hU2, hhat2, hbar2, G, hGsec, hGstep, hgrad,
    F, hF, Ujoint, hUjoint, hUscalar, hHjoint, hscalar, hscalarlim, hmeasure,
    hRm, hR, hRs, hRlim, ?_,
    Wiener.Evolution.ae_all_frozenTimeAverage_eq_eulerReactionStepProductProfile hp hbt g u w huw,
    Eventually.of_forall fun t j v => hphysical j t v⟩
  intro r
  exact ⟨hR r.q, fun j => hRs j r.q,
    Wiener.Evolution.tendsto_toLp_of_eLpNorm_sub r (fun j => hRs (σ j) r.q) (hR r.q)
      (hRlim r.val r.one_lt.le)⟩

end Wiener.Evolution
end
