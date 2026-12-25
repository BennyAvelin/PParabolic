/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartDistributionalIdentity
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.JointTest
import PParabolic.Existence.Reaction.HorizonRestriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Ordered smooth lifts over a bounded open domain. -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_CS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem smoothLifting_slice_extension
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hDb : Bornology.IsBounded D) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    ∃ g : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      ∀ x ∈ closure D, g x = F.toFun (x, t.val) := by
  obtain ⟨G, hG, hGc, hGnear⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let g : PParabolic.Space n → ℝ := fun x => G (x, t.val)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hG.comp (contDiff_id.prodMk contDiff_const)
  let K : Set (PParabolic.Space n) := (tsupport G).image Prod.fst
  have hK : IsCompact K := hGc.image continuous_fst
  have hsupport : tsupport g ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hGx : G (x, t.val) ≠ 0 := by
      simpa only [Function.mem_support, g] using hx
    exact ⟨(x, t.val), subset_closure hGx, rfl⟩
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hsupport
  refine ⟨g, hg, hgc, ?_⟩
  intro x hx
  have hxt : (x, t.val) ∈ closure D ×ˢ Set.Icc a b :=
    ⟨hx, ⟨t.property.1, t.property.2⟩⟩
  have hnear := hGnear (x, t.val) hxt
  exact hnear.self_of_nhds

private theorem smoothLift_approximant_positivePart_zeroTrace
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (v : PParabolic.Space n → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ)
    (hψone : ∀ x ∈ closure D, ψ x = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ x ∈ frontier D, g x ≤ 0) :
    ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toW1pFunction.toFun : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => max (v x + g x - ε) 0) ∧
      (∀ x ∈ D, x ∉ K → max (v x + g x - ε) 0 = 0) := by
  classical
  let u : PParabolic.Space n → ℝ := fun x => v x + g x - ε * ψ x
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    (hv.add hg).sub (hψ.const_smul ε)
  have huc : HasCompactSupport u := hvc.add hgc |>.sub (hψc.smul_left (f := fun _ => ε))
  let K : Set (PParabolic.Space n) := closure D ∩ {x | 0 ≤ u x}
  have hK : IsCompact K := hDb.isCompact_closure.inter_right
    (isClosed_Ici.preimage hu.continuous)
  have hKD : K ⊆ D := by
    intro x hx
    by_contra hxD
    have hfr : x ∈ frontier D := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hx.1, subset_closure hxD⟩
    have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxD (hvs hs))
    have hux : u x = v x + g x - ε * ψ x := rfl
    have hnonneg : 0 ≤ u x := hx.2
    rw [hux, hvx, hψone x hx.1] at hnonneg
    have hbound := hb x hfr
    simp only [zero_add] at hnonneg
    linarith
  have hmu : MemLp u p.q (volume.restrict D) :=
    (hu.continuous.memLp_of_hasCompactSupport huc).restrict D
  have hderivCont (i : Fin n) : Continuous (fun x => (fderiv ℝ u x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hmg (i : Fin n) : MemLp (fun x => (fderiv ℝ u x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
      (volume.restrict D) :=
    ((hderivCont i).memLp_of_hasCompactSupport (huc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
  let uw : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := u
      grad := fun x i => (fderiv ℝ u x) (PParabolic.FunctionSpaces.Internal.basisVec i)
      memLp := hmu
      gradMemLp := fun i => hmg i
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth hu }
  let up := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD uw
  have hs : ∀ x ∈ D, x ∉ K → up.toFun x = 0 := by
    intro x hx hxK
    have hnot : ¬ 0 ≤ u x := fun hux => hxK ⟨subset_closure hx, hux⟩
    change max (u x) 0 = 0
    exact max_eq_right (le_of_lt (lt_of_not_ge hnot))
  obtain ⟨w, hwv, _hwg⟩ := PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport
    p hD hK hKD up hs
  refine ⟨K, hK, hKD, w, ?_, ?_⟩
  · filter_upwards [hwv, ae_restrict_mem hD.measurableSet] with x hxw hxD
    have hxclosure : x ∈ closure D := subset_closure hxD
    change w.toFun x = up.toFun x at hxw
    rw [hxw]
    change max (v x + g x - ε * ψ x) 0 = max (v x + g x - ε) 0
    rw [hψone x hxclosure]
    simp only [mul_one]
  · intro x hx hxK
    have hxclosure : x ∈ closure D := subset_closure hx
    have hneg : ¬ 0 ≤ u x := by
      intro hux
      exact hxK ⟨hxclosure, hux⟩
    have huval : u x = v x + g x - ε := by
      simp only [u, hψone x hxclosure, mul_one]
    change max (v x + g x - ε) 0 = 0
    rw [← huval]
    exact max_eq_right (le_of_lt (lt_of_not_ge hneg))

private theorem positivePart_zeroTrace_of_localSupport
    {n : ℕ} {D K : Set (PParabolic.Space n)} {p : PParabolic.Exponent} {hD : IsOpen D}
    (hK : IsCompact K) (hKD : K ⊆ D) (z : PParabolic.Sobolev p hD)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun)
    (hs : ∀ x ∈ D, x ∉ K → max (u.toFun x) 0 = 0) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  let up := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD u
  have hzero : ∀ x ∈ D, x ∉ K → up.toFun x = 0 := by
    intro x hx hxK
    exact hs x hx hxK
  obtain ⟨w, hwv, _hwg⟩ := PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport
    p hD hK hKD up hzero
  change PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val
  apply PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z) w
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z,
    hu, hwv] with x hp hx hpx
  calc
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst x = max (z.val.fst x) 0 := hp
    _ = max (u.toFun x) 0 := by rw [hx]
    _ = up.toFun x := rfl
    _ = w.toFun x := hpx.symm

private theorem positivePart_zeroTrace_of_tendsto
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    {z : PParabolic.Sobolev p hD} {zs : ℕ → PParabolic.Sobolev p hD}
    (hz : Tendsto zs atTop (𝓝 z))
    (hzs : ∀ m, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zs m) ∈
      PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  have hlim := (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := hD)).tendsto z |>.comp hz
  exact (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).mem_of_tendsto hlim
    (Eventually.of_forall hzs)

private theorem positivePart_zeroTrace_of_all_positive_shifts
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (z b ψ : PParabolic.Sobolev p hD)
    (hε : ∀ ε : ℝ, 0 < ε →
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b - ε • ψ) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
    Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b - ε • ψ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b))) := by
  have hqcont : Continuous (fun ε : ℝ => z + b - ε • ψ) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hqε : Tendsto (fun ε : ℝ => z + b - ε • ψ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (z + b)) :=
    by simpa only [Function.comp_def, zero_smul, sub_zero] using
      hqcont.continuousAt.tendsto.comp hid
  have hPε : Tendsto (fun ε : ℝ =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b - ε • ψ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b))) :=
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := hD)).continuousAt.tendsto.comp hqε
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδpos (m : ℕ) : 0 < δ m := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hqδ : Tendsto (fun m => z + b - δ m • ψ) atTop (𝓝 (z + b)) := by
    simpa only [Function.comp_def, zero_smul, sub_zero] using
      hqcont.continuousAt.tendsto.comp hδlim
  have hmem : ∀ m, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z + b - δ m • ψ) ∈
      PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := fun m => hε (δ m) (hδpos m)
  exact ⟨positivePart_zeroTrace_of_tendsto p hD hqδ hmem, hPε⟩

private theorem exists_tendsto_supportedSmoothClass_sequence
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (z : PParabolic.Sobolev p hD) (hz : z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :
    ∃ φ : ℕ → PParabolic.Space n → ℝ,
      ∃ hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m),
      ∃ hc : ∀ m, HasCompactSupport (φ m),
        Tendsto (fun m => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m)
          (hφ m) (hc m)) atTop (𝓝 z) ∧ ∀ m, tsupport (φ m) ⊆ D := by
  classical
  have hcl : z ∈ closure {u : PParabolic.Sobolev p hD |
      u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} := by
    have hz' : z ∈ (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD : Set (PParabolic.Sobolev p hD)) := hz
    rw [PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p hD] at hz'
    exact hz'
  have hdist (m : ℕ) : ∃ q ∈ {u : PParabolic.Sobolev p hD |
      u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D},
      dist q z < 1 / ((m : ℝ) + 1) := by
    obtain ⟨q, hq, hdist⟩ := (Metric.mem_closure_iff.mp hcl)
      (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨q, hq, by simpa only [dist_comm] using hdist⟩
  choose q hq hqdist using hdist
  have hitem (m : ℕ) : ∃ φ : PParabolic.Space n → ℝ,
      ∃ hφ : ContDiff ℝ (⊤ : ℕ∞) φ, ∃ hc : HasCompactSupport φ,
      ∃ hs : tsupport φ ⊆ D,
        q m = PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc := by
    obtain ⟨φ, hφ, hc, hs, hval⟩ := hq m
    refine ⟨φ, hφ, hc, hs, ?_⟩
    apply Subtype.ext
    exact hval
  choose φ hφ hc hs heq using hitem
  have hδ : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd0 : Tendsto (fun m => dist (q m) z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun m => dist_nonneg) (fun m => (hqdist m).le)
  have hnorm : Tendsto (fun m => ‖q m - z‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hd0
  have hqconv : Tendsto q atTop (𝓝 z) :=
    (tendsto_iff_norm_sub_tendsto_zero).2 hnorm
  refine ⟨φ, hφ, hc, ⟨?_, hs⟩⟩
  apply hqconv.congr'
  exact Eventually.of_forall heq

private theorem sobolevClass_value_add_sub_smul_ae
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (u v w : PParabolic.Sobolev p hD) (c : ℝ) :
    (u + v - c • w).val.fst =ᵐ[volume.restrict D]
      (fun x => u.val.fst x + v.val.fst x - c * w.val.fst x) := by
  filter_upwards [Lp.coeFn_sub ((u + v).val.fst) (c • w.val.fst),
    Lp.coeFn_add u.val.fst v.val.fst, Lp.coeFn_smul c w.val.fst] with x hsub hadd hsm
  have hplus : (u + v).val.fst = u.val.fst + v.val.fst := rfl
  have hscalar : (c • w.val.fst) x = c * w.val.fst x := by
    calc
      (c • w.val.fst) x = c • w.val.fst x := hsm
      _ = c * w.val.fst x := by simp only [smul_eq_mul]
  calc
    (u + v - c • w).val.fst x = ((u + v).val.fst - c • w.val.fst) x := rfl
    _ = (u + v).val.fst x - (c • w.val.fst) x := hsub
    _ = u.val.fst x + v.val.fst x - c * w.val.fst x := by
      rw [hplus, hadd, hscalar]
      simp only [Pi.add_apply]

private theorem sobolevClass_value_add_ae
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (u v : PParabolic.Sobolev p hD) :
    (u + v).val.fst =ᵐ[volume.restrict D]
      (fun x => u.val.fst x + v.val.fst x) := by
  filter_upwards [Lp.coeFn_add u.val.fst v.val.fst] with x hadd
  have hplus : (u + v).val.fst = u.val.fst + v.val.fst := rfl
  calc
    (u + v).val.fst x = (u.val.fst + v.val.fst) x := by rw [hplus]
    _ = u.val.fst x + v.val.fst x := hadd

private theorem orderedLift_shift_zeroTrace
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (vFull : PParabolic.Sobolev p hD)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hb : ∀ x ∈ frontier D, g x ≤ 0)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψone : ∀ x ∈ closure D, ψ x = 1)
    (φ : ℕ → PParabolic.Space n → ℝ) (hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m))
    (hc : ∀ m, HasCompactSupport (φ m))
    (hφconv : Tendsto (fun m => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m)
      (hφ m) (hc m)) atTop (𝓝 vFull))
    (hφsupport : ∀ m, tsupport (φ m) ⊆ D) :
    ∀ ε : ℝ, 0 < ε →
      (∀ m : ℕ,
        ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
          PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
              PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
              ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc) ∈
                PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
          (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
              PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
              ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc)).val.fst =ᵐ[
                volume.restrict D] (fun x => max (φ m x + g x - ε) 0) ∧
          (∀ x ∈ D, x ∉ K → max (φ m x + g x - ε) 0 = 0)) ∧
      Tendsto (fun m : ℕ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
          ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vFull + PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc))) := by
  intro ε hε
  let gClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  let ψClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
  let q : ℕ → PParabolic.Sobolev p hD := fun m =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) + gClass - ε • ψClass
  have hqconv : Tendsto q atTop (𝓝 (vFull + gClass - ε • ψClass)) := by
    have hmap : Continuous (fun v : PParabolic.Sobolev p hD => v + gClass - ε • ψClass) :=
      (continuous_id.add continuous_const).sub continuous_const
    simpa only [q, Function.comp_def] using hmap.continuousAt.tendsto.comp hφconv
  have hqvalue (m : ℕ) : (q m).val.fst =ᵐ[volume.restrict D]
      (fun x => φ m x + g x - ε) := by
    have hformula := sobolevClass_value_add_sub_smul_ae p hD
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m)) gClass ψClass ε
    filter_upwards [hformula,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD (φ m) (hφ m) (hc m) |>.1,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD g hg hgc |>.1,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD ψ hψ hψc |>.1,
      ae_restrict_mem hD.measurableSet] with x hformula hφae hgae hψae hxD
    have hxcl : x ∈ closure D := subset_closure hxD
    rw [hformula, hφae, hgae, hψae, hψone x hxcl]
    ring
  have hqK (m : ℕ) : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)).val.fst =ᵐ[volume.restrict D]
        (fun x => max (φ m x + g x - ε) 0) ∧
      (∀ x ∈ D, x ∉ K → max (φ m x + g x - ε) 0 = 0) := by
    obtain ⟨K, hK, hKD, w, hw, hzero⟩ := smoothLift_approximant_positivePart_zeroTrace
      hD hDb p (φ m) (hφ m) (hc m) (hφsupport m) g hg hgc ψ hψ hψc
      hψone hε hb
    have hval : (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)).val.fst =ᵐ[volume.restrict D]
        w.toFun := by
      filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (q m), hqvalue m, hw]
        with x hp hq hwx
      calc
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)).val.fst x = max ((q m).val.fst x) 0 := hp
        _ = max (φ m x + g x - ε) 0 := by rw [hq]
        _ = w.toFun x := hwx.symm
    have htrace : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m) ∈
        PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
      change PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)).val
      exact PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)) w hval
    have hsource : (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)).val.fst =ᵐ[
        volume.restrict D] (fun x => max (φ m x + g x - ε) 0) := by
      filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (q m),
        hqvalue m] with x hp hq
      rw [hp, hq]
    exact ⟨K, hK, hKD, htrace, hsource, hzero⟩
  have hPconv : Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q m)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (vFull + gClass - ε • ψClass))) :=
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := hD)).tendsto
      (vFull + gClass - ε • ψClass) |>.comp hqconv
  exact ⟨(fun m => by simpa only [q, gClass, ψClass] using hqK m),
    by simpa only [q, gClass, ψClass] using hPconv⟩

private theorem orderedLift_positivePart_value
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hD : IsOpen D)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (z : PParabolic.MixedGraph p hD)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgeq : ∀ x ∈ closure D, g x = F.toFun (x, t.val)) :
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z +
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc)).val.fst =ᵐ[volume.restrict D]
      (fun x => max (z.val.snd x + F.toFun (x, t.val)) 0) := by
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z +
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc),
    sobolevClass_value_add_ae p hD (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z)
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc),
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD g hg hgc).1,
    z.property, ae_restrict_mem hD.measurableSet] with x hp hadd hgx hz hxD
  have hxcl : x ∈ closure D := subset_closure hxD
  have hsource :
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z).val.fst x = z.val.fst.val.fst x := rfl
  rw [hp, hadd, hsource, hz, hgx, hgeq x hxcl]

private theorem orderedLift_positivePart_all_shifts
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (z : PParabolic.MixedGraph p hD)
    (hb : ∀ x ∈ frontier D, F.toFun (x, t.val) ≤ 0) :
    ∃ g : PParabolic.Space n → ℝ, ∃ hg : ContDiff ℝ (⊤ : ℕ∞) g,
    ∃ hgc : HasCompactSupport g,
    (∀ x ∈ closure D, g x = F.toFun (x, t.val)) ∧
    ∃ ψ : PParabolic.Space n → ℝ, ∃ hψ : ContDiff ℝ (⊤ : ℕ∞) ψ,
    ∃ hψc : HasCompactSupport ψ,
    (∀ x ∈ closure D, ψ x = 1) ∧
      let vFull := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z
      let gClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
      let ψClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
      (∀ ε : ℝ, 0 < ε →
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (vFull + gClass - ε • ψClass) ∈
          PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) := by
  classical
  obtain ⟨g, hg, hgc, hgeq⟩ := smoothLifting_slice_extension hDb F t
  obtain ⟨ψ, hψ, hψc, hψs, _hψ01, hψnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hDb.isCompact_closure isOpen_univ (subset_univ _)
  have hψone (x : PParabolic.Space n) (hx : x ∈ closure D) : ψ x = 1 :=
    hψnear.self_of_nhdsSet x hx
  let vFull := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z
  let gClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  let ψClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
  let liftedClass : PParabolic.Sobolev p hD := vFull + gClass
  let shiftedClass : ℝ → PParabolic.Sobolev p hD := fun ε => liftedClass - ε • ψClass
  let shiftedPositivePart : ℝ → PParabolic.Sobolev p hD := fun ε =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedClass ε)
  have hv0 : vFull ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    change z.val.fst.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
    exact z.val.fst.property
  obtain ⟨φ, hφ, hc, hφconv, hφsupport⟩ :=
    exists_tendsto_supportedSmoothClass_sequence p hD vFull hv0
  have hboundary : ∀ x ∈ frontier D, g x ≤ 0 := by
    intro x hx
    rw [hgeq x (frontier_subset_closure hx)]
    exact hb x hx
  have happ := orderedLift_shift_zeroTrace hD hDb p vFull g hg hgc hboundary
    ψ hψ hψc hψone φ hφ hc hφconv hφsupport
  have hshift (ε : ℝ) (hε : 0 < ε) :
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (vFull + gClass - ε • ψClass) ∈
        PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    obtain ⟨hmemK, hlim⟩ := happ ε hε
    have hmem (m : ℕ) :
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc) ∈
              PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
      rcases hmemK m with ⟨K, hK, hKD, htrace, hvalue, hzero⟩
      exact htrace
    exact (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).mem_of_tendsto hlim
      (Eventually.of_forall hmem)
  exact ⟨g, hg, hgc, hgeq, ψ, hψ, hψc, hψone, hshift⟩

private theorem orderedLift_boundary_collar
    {n : ℕ} {D U : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D)
    (hDU : closure D ⊆ U) {h : PParabolic.Space n → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (hb : ∀ x ∈ frontier D, h x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set (PParabolic.Space n), IsOpen O ∧ frontier D ⊆ O ∧
      ∀ x ∈ O ∩ closure D, h x < ε := by
  have hK : IsCompact (closure D) := hDb.isCompact_closure
  have hc : ContinuousOn h (closure D) := hh.continuousOn.mono hDU
  have hUC : UniformContinuousOn h (closure D) := hK.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuousOn_iff.mp hUC) ε hε
  let O : Set (PParabolic.Space n) := ⋃ y : frontier D, Metric.ball (y : PParabolic.Space n) δ
  have hO : IsOpen O := isOpen_iUnion fun y => Metric.isOpen_ball
  refine ⟨O, hO, ?_, ?_⟩
  · intro y hy
    change y ∈ ⋃ y : frontier D, Metric.ball (y : PParabolic.Space n) δ
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self hδ⟩
  · intro x hx
    rcases hx with ⟨hxO, hxK⟩
    rcases Set.mem_iUnion.mp hxO with ⟨y, hxy⟩
    have hyK : (y : PParabolic.Space n) ∈ closure D := frontier_subset_closure y.property
    have hd : dist x y < δ := Metric.mem_ball.mp hxy
    have hhxy := hclose x hxK (y : PParabolic.Space n) hyK hd
    have hval : dist (h x) (h y) = |h x - h y| := Real.dist_eq _ _
    rw [hval] at hhxy
    have hy := hb y y.property
    have hupper : h x - h y < ε := (abs_lt.mp hhxy).2
    linarith

private theorem orderedLift_fixedTimeApproximation
    {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgbound : ∀ x ∈ frontier D, g x ≤ 0)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψone : ∀ x ∈ closure D, ψ x = 1)
    (vFull : PParabolic.Sobolev p hD) (hv0 : vFull ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :
    (∀ ε : ℝ, 0 < ε →
      ∃ O : Set (PParabolic.Space n), IsOpen O ∧ frontier D ⊆ O ∧
        ∀ x ∈ O ∩ closure D, g x < ε) ∧
    (∃ φ : ℕ → PParabolic.Space n → ℝ,
      ∃ hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m),
      ∃ hc : ∀ m, HasCompactSupport (φ m),
        let φClass : ℕ → PParabolic.Sobolev p hD := fun m =>
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m)
        Tendsto φClass atTop (𝓝 vFull) ∧ (∀ m, tsupport (φ m) ⊆ D) ∧
    (∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc) ∈
              PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc)).val.fst =ᵐ[
              volume.restrict D] (fun x => max (φ m x + g x - ε) 0) ∧
        (∀ x ∈ D, x ∉ K → max (φ m x + g x - ε) 0 = 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
          ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc))
        atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vFull + PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc))))) := by
  have hcollar : ∀ ε : ℝ, 0 < ε →
      ∃ O : Set (PParabolic.Space n), IsOpen O ∧ frontier D ⊆ O ∧
        ∀ x ∈ O ∩ closure D, g x < ε := by
    intro ε hε
    exact orderedLift_boundary_collar hDb (subset_univ _) hg.contDiffOn hgbound hε
  obtain ⟨φ, hφ, hc, hφconv, hφsupport⟩ :=
    exists_tendsto_supportedSmoothClass_sequence p hD vFull hv0
  let gClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  let ψClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
  have happm : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
            gClass - ε • ψClass) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
            gClass - ε • ψClass)).val.fst =ᵐ[volume.restrict D]
              (fun x => max (φ m x + g x - ε) 0) ∧
        (∀ x ∈ D, x ∉ K → max (φ m x + g x - ε) 0 = 0) := by
    have happ := orderedLift_shift_zeroTrace hD hDb p vFull g hg hgc hgbound
      ψ hψ hψc hψone φ hφ hc hφconv hφsupport
    intro ε hε m
    simpa only [gClass, ψClass] using (happ ε hε).1 m
  have hposm : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m) +
          gClass - ε • ψClass)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (vFull + gClass - ε • ψClass))) := by
    intro ε hε
    have hmap : Continuous (fun q : PParabolic.Sobolev p hD =>
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (q + gClass - ε • ψClass)) :=
      PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp
        ((continuous_id.add continuous_const).sub continuous_const)
    exact hmap.continuousAt.tendsto.comp hφconv
  exact ⟨hcollar, φ, hφ, hc, hφconv, hφsupport,
    by simpa only [gClass, ψClass] using happm,
    by simpa only [gClass, ψClass] using hposm⟩

private theorem orderedLift_fixedTimeSourceApproximation
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgeq : ∀ x ∈ closure D, g x = F.toFun (x,t.val))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψone : ∀ x ∈ closure D, ψ x = 1)
    (vFull : PParabolic.Sobolev p hD) (hv0 : vFull ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
    (hb : ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0) :
    ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc).val.fst :
      PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => F.toFun (x,t.val)) ∧
    ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc).val.fst :
      PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun _ => 1) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ O : Set (PParabolic.Space n), IsOpen O ∧ frontier D ⊆ O ∧
        ∀ x ∈ O ∩ closure D, F.toFun (x,t.val) < ε) ∧
    (∃ φ : ℕ → PParabolic.Space n → ℝ,
      ∃ hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m),
      ∃ hc : ∀ m, HasCompactSupport (φ m),
        let φClass : ℕ → PParabolic.Sobolev p hD := fun m =>
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m)
        let shiftedApprox : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
          φClass m + PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
        let shiftedApproxPositivePart : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
          PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedApprox ε m)
        Tendsto φClass atTop (𝓝 vFull) ∧
        (∀ m, tsupport (φ m) ⊆ D) ∧
        (∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
          ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
            shiftedApproxPositivePart ε m ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
            (shiftedApproxPositivePart ε m).val.fst =ᵐ[volume.restrict D]
              (fun x => max (φ m x + F.toFun (x,t.val) - ε) 0) ∧
            (∀ x ∈ D, x ∉ K → max (φ m x + F.toFun (x,t.val) - ε) 0 = 0)) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (shiftedApproxPositivePart ε) atTop
            (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
              (vFull + PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
                ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc))))) := by
  have hgbound : ∀ x ∈ frontier D, g x ≤ 0 := by
    intro x hx
    rw [hgeq x (frontier_subset_closure hx)]
    exact hb x hx
  have hℓvalue : ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc).val.fst :
      PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => F.toFun (x,t.val)) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD g hg hgc |>.1,
      ae_restrict_mem hD.measurableSet] with x hgx hxD
    exact hgx.trans (hgeq x (subset_closure hxD))
  have hχvalue : ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc).val.fst :
      PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun _ => 1) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD ψ hψ hψc |>.1,
      ae_restrict_mem hD.measurableSet] with x hχx hxD
    exact hχx.trans (hψone x (subset_closure hxD))
  have hData := orderedLift_fixedTimeApproximation hD hDb p g hg hgc hgbound
    ψ hψ hψc hψone vFull hv0
  rcases hData with ⟨hcollar,hseq⟩
  rcases hseq with ⟨φ,hφ,hc,hφconv,hφsupport,happm,hposm⟩
  have hcollarF : ∀ ε : ℝ, 0 < ε →
      ∃ O : Set (PParabolic.Space n), IsOpen O ∧ frontier D ⊆ O ∧
        ∀ x ∈ O ∩ closure D, F.toFun (x,t.val) < ε := by
    intro ε hε
    obtain ⟨O,hO,hfront,hsmall⟩ := hcollar ε hε
    refine ⟨O,hO,hfront,?_⟩
    intro x hx
    rw [← hgeq x hx.2]
    exact hsmall x hx
  let φClass : ℕ → PParabolic.Sobolev p hD := fun m =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m)
  let ℓ : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  let χ : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
  let shiftedApprox : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
    φClass m + ℓ - ε • χ
  let shiftedApproxPositivePart : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedApprox ε m)
  have happm' : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        shiftedApproxPositivePart ε m ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
        (shiftedApproxPositivePart ε m).val.fst =ᵐ[volume.restrict D]
          (fun x => max (φ m x + F.toFun (x,t.val) - ε) 0) ∧
        (∀ x ∈ D, x ∉ K → max (φ m x + F.toFun (x,t.val) - ε) 0 = 0) := by
    intro ε hε m
    obtain ⟨K,hK,hKD,htrace,hvalue,hzero⟩ := happm ε hε m
    have hvalue' : (shiftedApproxPositivePart ε m).val.fst =ᵐ[volume.restrict D]
        (fun x => max (φ m x + F.toFun (x,t.val) - ε) 0) := by
      filter_upwards [hvalue,ae_restrict_mem hD.measurableSet] with x hx hxD
      rw [hx,hgeq x (subset_closure hxD)]
    have hzero' : ∀ x ∈ D, x ∉ K →
        max (φ m x + F.toFun (x,t.val) - ε) 0 = 0 := by
      intro x hx hxK
      rw [← hgeq x (subset_closure hx)]
      exact hzero x hx hxK
    have htrace' : shiftedApproxPositivePart ε m ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
      simpa only [shiftedApproxPositivePart,shiftedApprox,ℓ,χ,φClass] using htrace
    exact ⟨K,hK,hKD,htrace',hvalue',hzero'⟩
  have hposm' : ∀ ε : ℝ, 0 < ε →
      Tendsto (shiftedApproxPositivePart ε) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vFull + PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc))) := by
    intro ε hε
    simpa only [shiftedApproxPositivePart,shiftedApprox,ℓ,χ,φClass] using hposm ε hε
  exact ⟨hℓvalue,hχvalue,hcollarF,φ,hφ,hc,hφconv,hφsupport,happm',hposm'⟩

private theorem orderedLift_positivePart_sourceValueData
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (z : PParabolic.MixedGraph p hD)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgeq : ∀ x ∈ closure D, g x = F.toFun (x,t.val)) :
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z +
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc)).val.fst =ᵐ[
          volume.restrict D]
      (fun x => max (z.val.snd x + F.toFun (x,t.val)) 0) ∧
    MemLp (fun x => max (z.val.snd x + F.toFun (x,t.val)) 0) 2
      (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ x ∈ D, max (z.val.snd x + F.toFun (x,t.val)) 0 ≤
      |z.val.snd x| + |F.toFun (x,t.val)|) := by
  have hvalue := orderedLift_positivePart_value hD p F t z g hg hgc hgeq
  have hFmem := PParabolic.Existence.Internal.Replacement.memLp_lifting_value hD hDb F t 2
  let Fvalue : PParabolic.FunctionSpaces.ValueLp D := hFmem.toLp (fun x => F.toFun (x, t.val))
  have hmax : MemLp (fun x => max (z.val.snd x + F.toFun (x, t.val)) 0) 2
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hpos := Lp.memLp (Lp.posPart (z.val.snd + Fvalue))
    have hval : (Lp.posPart (z.val.snd + Fvalue) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z.val.snd x + F.toFun (x, t.val)) 0) := by
      filter_upwards [Lp.coeFn_posPart (z.val.snd + Fvalue),
        Lp.coeFn_add z.val.snd Fvalue, hFmem.coeFn_toLp] with x hp hadd hFx
      have hFx' : Fvalue x = F.toFun (x, t.val) := by
        change (hFmem.toLp (fun x => F.toFun (x, t.val))) x = _
        exact hFx
      rw [hp, hadd]
      simp only [Pi.add_apply]
      rw [hFx']
    exact (memLp_congr_ae hval).mp hpos
  have hbound (x : PParabolic.Space n) (_hx : x ∈ D) :
      max (z.val.snd x + F.toFun (x, t.val)) 0 ≤
        |z.val.snd x| + |F.toFun (x, t.val)| := by
    apply max_le
    · exact (le_abs_self _).trans (abs_add_le _ _)
    · positivity
  exact ⟨hvalue, hmax, hbound⟩

/-- The ordered-lift positive part has zero trace and its literal source value
belongs to L², with every approximation limit used in the fixed-time proof. -/
private theorem source_orderedLift_zeroTrace_proof_step
    {n : ℕ} (_hn : 1 ≤ n) {D : Set (PParabolic.Space n)} {a b : ℝ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (_hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (z : PParabolic.MixedGraph p hD)
    (hb : ∀ x ∈ frontier D, F.toFun (x, t.val) ≤ 0) :
    ∃ ℓ : PParabolic.Sobolev p hD,
    ((ℓ.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun x => F.toFun (x,t.val))) ∧
    ∃ χ : PParabolic.Sobolev p hD,
    ((χ.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun _ => 1)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ O : Set (PParabolic.Space n), IsOpen O ∧ frontier D ⊆ O ∧
        ∀ x ∈ O ∩ closure D, F.toFun (x,t.val) < ε) ∧
      let vFull := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z
      let liftedClass : PParabolic.Sobolev p hD := vFull + ℓ
      let shiftedClass : ℝ → PParabolic.Sobolev p hD := fun ε => liftedClass - ε • χ
      let shiftedPositivePart : ℝ → PParabolic.Sobolev p hD := fun ε =>
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedClass ε)
      (∃ φ : ℕ → PParabolic.Space n → ℝ,
        ∃ hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m),
        ∃ hc : ∀ m, HasCompactSupport (φ m),
        let φClass : ℕ → PParabolic.Sobolev p hD := fun m =>
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m)
        let shiftedApprox : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
          φClass m + ℓ - ε • χ
        let shiftedApproxPositivePart : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
          PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedApprox ε m)
        Tendsto φClass atTop (𝓝 vFull) ∧
        (∀ m, tsupport (φ m) ⊆ D) ∧
      (∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
        ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
          shiftedApproxPositivePart ε m ∈
            PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
          (shiftedApproxPositivePart ε m).val.fst =ᵐ[volume.restrict D]
              (fun x => max (φ m x + F.toFun (x,t.val) - ε) 0) ∧
          (∀ x ∈ D, x ∉ K → max (φ m x + F.toFun (x,t.val) - ε) 0 = 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (shiftedApproxPositivePart ε) atTop (𝓝 (shiftedPositivePart ε)))) ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass liftedClass ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass liftedClass).val.fst =ᵐ[volume.restrict D]
        (fun x => max (z.val.snd x + F.toFun (x, t.val)) 0) ∧
      (∀ ε : ℝ, 0 < ε →
        shiftedPositivePart ε ∈
          PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) ∧
      Tendsto shiftedPositivePart
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass liftedClass)) ∧
      MemLp (fun x => max (z.val.snd x + F.toFun (x, t.val)) 0) 2
        (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ x ∈ D,
        max (z.val.snd x + F.toFun (x, t.val)) 0 ≤
          |z.val.snd x| + |F.toFun (x, t.val)| := by
  obtain ⟨g, hg, hgc, hgeq, ψ, hψ, hψc, hψone, hshift⟩ :=
    orderedLift_positivePart_all_shifts hD hDb p F t z hb
  let vFull := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z
  let gClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  let ψClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
  let ℓ : PParabolic.Sobolev p hD := gClass
  let χ : PParabolic.Sobolev p hD := ψClass
  let liftedClass : PParabolic.Sobolev p hD := vFull + ℓ
  let shiftedClass : ℝ → PParabolic.Sobolev p hD := fun ε => liftedClass - ε • χ
  let shiftedPositivePart : ℝ → PParabolic.Sobolev p hD := fun ε =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedClass ε)
  have hv0 : vFull ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    change z.val.fst.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
    exact z.val.fst.property
  have hData := orderedLift_fixedTimeSourceApproximation hD hDb p F t
    g hg hgc hgeq ψ hψ hψc hψone vFull hv0 hb
  rcases hData with ⟨hℓvalue,hData⟩
  rcases hData with ⟨hχvalue,hData⟩
  rcases hData with ⟨hcollarF,hsequence⟩
  rcases hsequence with ⟨φ,hφ,hc,hφconv,hφsupport,happm,hposm⟩
  let φClass : ℕ → PParabolic.Sobolev p hD := fun m =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hc m)
  let shiftedApprox : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
    φClass m + ℓ - ε • χ
  let shiftedApproxPositivePart : ℝ → ℕ → PParabolic.Sobolev p hD := fun ε m =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (shiftedApprox ε m)
  have hlimits := positivePart_zeroTrace_of_all_positive_shifts p hD vFull
    gClass ψClass hshift
  have hsourceData := orderedLift_positivePart_sourceValueData hD hDb p F t z
    g hg hgc hgeq
  refine ⟨ℓ,hℓvalue,χ,hχvalue,hcollarF,?_⟩
  constructor
  · refine ⟨φ,hφ,hc, hφconv, ⟨hφsupport, ⟨?_, ?_⟩⟩⟩
    · intro ε hε
      simpa only [shiftedApprox,shiftedApproxPositivePart,shiftedPositivePart,
        shiftedClass,liftedClass,ℓ,χ,φClass,gClass,ψClass] using happm ε hε
    · simpa only [shiftedApprox,shiftedApproxPositivePart,shiftedPositivePart,
        shiftedClass,liftedClass,ℓ,χ,φClass,gClass,ψClass] using hposm
  · constructor
    · exact hlimits.1
    · constructor
      · simpa only [liftedClass,ℓ,gClass] using hsourceData.1
      · constructor
        · intro ε hε
          simpa only [shiftedPositivePart,shiftedClass,liftedClass,ℓ,χ,gClass,ψClass]
            using hshift ε hε
        · constructor
          · simpa only [shiftedPositivePart,shiftedClass,liftedClass,ℓ,χ,gClass,ψClass]
              using hlimits.2
          · exact ⟨hsourceData.2.1,hsourceData.2.2⟩

/-- A continuous lift that is nonpositive on the frontier is below every
positive tolerance in a relative open collar of that frontier. -/
private theorem orderedLift_positivePartSobolev_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (z : PParabolic.Sobolev p hD) :
    ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst‖ ≤ ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [PParabolic.Sobolev.norm_eq, PParabolic.Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _)
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le z) p.pos.le))
    (one_div_pos.mpr p.pos).le

private theorem compactSmoothSlice
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (t : ℝ) :
    ∃ g : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      ∀ x, g x = G (x,t) := by
  let g : PParabolic.Space n → ℝ := fun x => G (x,t)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hG.comp (contDiff_id.prodMk contDiff_const)
  let K : Set (PParabolic.Space n) := (tsupport G).image Prod.fst
  have hK : IsCompact K := hGc.image continuous_fst
  have hsupport : tsupport g ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hGx : G (x,t) ≠ 0 := by
      simpa only [Function.mem_support, g] using hx
    exact ⟨(x,t), subset_closure hGx, rfl⟩
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hsupport
  exact ⟨g,hg,hgc,fun _ => rfl⟩

private theorem orderedLift_positivePart_zeroTrace_at_time
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGEq : ∀ z ∈ closure D ×ˢ Set.Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (ℓ : ℝ → PParabolic.Sobolev p hD)
    (hℓv : ∀ t, ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => G (x,t)))
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (z : PParabolic.MixedGraph p hD)
    (hb : ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z + ℓ t.val) ∈
        PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  classical
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime a b := PParabolic.FunctionSpaces.Evolution.Time.toClosed t
  obtain ⟨g, hg, hgc, hgeq⟩ := compactSmoothSlice hG hGc t.val
  have hgeqF : ∀ x ∈ closure D, g x = F.toFun (x,t.val) := by
    intro x hx
    have hpoint := hGEq (x,t.val) ⟨hx,⟨t.property.1.le,t.property.2.le⟩⟩
    exact (hgeq x).trans hpoint.eq_of_nhds
  have hgb : ∀ x ∈ frontier D, g x ≤ 0 := by
    intro x hx
    rw [hgeqF x (frontier_subset_closure hx)]
    exact hb x hx
  let vFull := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z
  let gClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  obtain ⟨ψ, hψ, hψc, _hsψ, _hψ01, hψnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hDb.isCompact_closure isOpen_univ (subset_univ _)
  have hψone (x : PParabolic.Space n) (hx : x ∈ closure D) : ψ x = 1 :=
    hψnear.self_of_nhdsSet x hx
  let ψClass := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc
  have hv0 : vFull ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    change z.val.fst.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
    exact z.val.fst.property
  obtain ⟨φ, hφ, hcφ, hφconv, hφsupport⟩ :=
    exists_tendsto_supportedSmoothClass_sequence p hD vFull hv0
  have happ := orderedLift_shift_zeroTrace hD hDb p vFull g hg hgc hgb
    ψ hψ hψc hψone φ hφ hcφ hφconv hφsupport
  have hshift : ∀ ε : ℝ, 0 < ε →
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (vFull + gClass - ε • ψClass) ∈
        PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    intro ε hε
    obtain ⟨hmemK, hlim⟩ := happ ε hε
    have hmem (m : ℕ) :
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ m) (hφ m) (hcφ m) +
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc -
            ε • PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD ψ hψ hψc) ∈
              PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
      rcases hmemK m with ⟨K, hK, hKD, htrace, hvalue, hzero⟩
      exact htrace
    exact (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).mem_of_tendsto hlim
      (Eventually.of_forall hmem)
  have hlimit := positivePart_zeroTrace_of_all_positive_shifts p hD vFull gClass ψClass hshift
  have hclass : gClass = ℓ t.val := by
    apply PParabolic.Sobolev.value_injective p hD
    apply Lp.ext
    have hgeqAE : (fun x : PParabolic.Space n => g x) =ᵐ[volume.restrict D]
        (fun x => G (x,t.val)) := by
      filter_upwards [] with x
      exact hgeq x
    exact (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD g hg hgc |>.1).trans
      (hgeqAE.trans (hℓv t.val).symm)
  change PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z + ℓ t.val) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD
  rw [← hclass]
  exact hlimit.1

private theorem orderedLift_positivePartSobolevPath_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ : ℝ → PParabolic.Sobolev p hD) (hℓ : Continuous ℓ) :
    let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
    AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  classical
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
  let : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
      (PParabolic.Sobolev p hD) := ⟨Or.inl inferInstance⟩
  have hℓsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ℓ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (hℓ.comp continuous_subtype_val).aestronglyMeasurable
  obtain ⟨Cℓ, hCℓ⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hℓ.continuousOn
  have hℓbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖ℓ t.val‖ ≤ Cℓ := by
    filter_upwards with t
    exact hCℓ t.val ⟨t.property.1.le, t.property.2.le⟩
  have hℓmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ℓ t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.of_bound hℓsm Cℓ hℓbound
  have hwsob : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hu
  let Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val
  have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hwsob.add hℓmem
  have hPcont : Continuous (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (p := p) (ho := hD)) :=
    PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass
  have hPsm : AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hPcont.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  have hPbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖P t‖ ≤ ‖Z t‖ :=
    Eventually.of_forall fun t => orderedLift_positivePartSobolev_norm_le p hD (Z t)
  have hPmem : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hZ.of_le hPsm hPbound
  exact ⟨hPsm,hPmem⟩

private theorem orderedLift_positivePartL2Path_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val))) :
    let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
      Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) +
        L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    AEStronglyMeasurable Q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0)) := by
  classical
  let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) +
      L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hLsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (L.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)).aestronglyMeasurable
  obtain ⟨CL, hCL⟩ := (isCompact_range L.continuous).isBounded.exists_norm_le
  have hLbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ‖L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ CL := by
    filter_upwards with t
    exact hCL (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (mem_range_self _)
  have hLmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    MemLp.of_bound hLsm CL hLbound
  have hUmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).comp_memLp' hu
  let ZH : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hZHsm : AEStronglyMeasurable ZH (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hUmem.aestronglyMeasurable.add hLsm
  have hZHmem : MemLp ZH p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hUmem.add hLmem
  have hQsm : AEStronglyMeasurable Q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (MeasureTheory.Lp.continuous_posPart (p := (2 : ℝ≥0∞))
      (μ := PParabolic.FunctionSpaces.spatialMeasure D)).comp_aestronglyMeasurable hZHsm
  have hQbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖Q t‖ ≤ ‖ZH t‖ := by
    filter_upwards with t
    change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
      (max_eq_right le_rfl) (ZH t)‖ ≤ ‖ZH t‖
    simpa using LipschitzWith.norm_compLp_le
      MeasureTheory.Lp.lipschitzWith_pos_part (max_eq_right le_rfl) (ZH t)
  have hQmem : MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hZHmem.of_le hQsm hQbound
  have hQvalue (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0) := by
    filter_upwards [Lp.coeFn_posPart (ZH t),
      Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
        (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)),
      hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
      ae_restrict_mem hD.measurableSet] with x hp hadd hl hxd
    exact hp.trans (by
      rw [hadd]
      have hincl : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = (u t).val.snd := rfl
      rw [hincl, Pi.add_apply, hl]
      rfl)
  exact ⟨hQsm,hQmem,hQvalue⟩

private theorem orderedLift_positivePart_sameValue
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (G : PParabolic.Space n × ℝ → ℝ)
    (hGEq : ∀ z ∈ closure D ×ˢ Set.Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (ℓ : ℝ → PParabolic.Sobolev p hD)
    (hℓv : ∀ t, ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => G (x,t)))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val))) :
    let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
    let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
      Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) +
        L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    ∀ t, (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q t : PParabolic.Space n → ℝ) := by
  classical
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
  let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) +
      L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  let Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val
  let ZH : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hvalue (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Lp.posPart (ZH t) : PParabolic.Space n → ℝ) := by
    have hGval : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (ℓ t.val).val.fst x = F.toFun (x, t.val) := by
      filter_upwards [hℓv t.val, ae_restrict_mem hD.measurableSet] with x hx hxd
      have hxe := hGEq (x, t.val) ⟨subset_closure hxd,
        ⟨t.property.1.le, t.property.2.le⟩⟩
      exact hx.trans (hxe.eq_of_nhds)
    have hLval : (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => F.toFun (x,t.val)) := hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hZscalar : (Z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (ZH t : PParabolic.Space n → ℝ) := by
      filter_upwards [Lp.coeFn_add
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst (ℓ t.val).val.fst,
        (u t).property, hGval, hLval,
        Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))] with
        x hadd hwprop hgx hLx haddH
      have hincl : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = (u t).val.snd := rfl
      have hfst : (Z t).val.fst =
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst + (ℓ t.val).val.fst := by
        rfl
      have hmapval : (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst =
          (u t).val.fst.val.fst := by
        rfl
      rw [hfst, hadd, haddH, hmapval, hincl]
      change (u t).val.fst.val.fst x + (ℓ t.val).val.fst x =
        (u t).val.snd x + (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x
      rw [hwprop, hgx, hLx]
    have hvalue : (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (Lp.posPart (ZH t) : PParabolic.Space n → ℝ) := by
      filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t),
        Lp.coeFn_posPart (ZH t), hZscalar] with x hp hpos hscalar
      rw [hp, hpos, hscalar]
    exact hvalue
  change ∀ τ : PParabolic.FunctionSpaces.Evolution.Time a b,
    (P τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q τ : PParabolic.Space n → ℝ)
  intro τ
  simpa only [Q, ZH] using hvalue τ

private theorem orderedLift_positivePart_measurability_core
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (G : PParabolic.Space n × ℝ → ℝ) (hGEq : ∀ z ∈ closure D ×ˢ Set.Icc a b,
      G =ᶠ[𝓝 z] F.toFun)
    (ℓ : ℝ → PParabolic.Sobolev p hD) (hℓ : Continuous ℓ)
    (hℓv : ∀ t, ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => G (x,t)))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val))) :
    let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
    let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
      Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) +
        L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ t, (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0)) ∧
    AEStronglyMeasurable Q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0)) ∧
    (∀ t, (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (Q t : PParabolic.Space n → ℝ)) := by
  classical
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
  let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) +
      L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hsob := orderedLift_positivePartSobolevPath_memLp hD p u hu ℓ hℓ
  have hL2 := orderedLift_positivePartL2Path_memLp hD p F u hu L hL
  have hsame := orderedLift_positivePart_sameValue hD p F u G hGEq ℓ hℓv L hL
  have hmax (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0) :=
    (hsame t).trans (hL2.2.2 t)
  exact ⟨hsob.1,hsob.2,hmax,hL2.1,hL2.2.1,hL2.2.2,hsame⟩

private theorem orderedLift_positivePart_measurability_min
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (G : PParabolic.Space n × ℝ → ℝ) (hGEq : ∀ z ∈ closure D ×ˢ Set.Icc a b,
      G =ᶠ[𝓝 z] F.toFun)
    (ℓ : ℝ → PParabolic.Sobolev p hD) (hℓ : Continuous ℓ)
    (hℓv : ∀ t, ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => G (x,t)))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val))) :
    let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
    AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ t, (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0)) := by
  classical
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
  have hsob := orderedLift_positivePartSobolevPath_memLp hD p u hu ℓ hℓ
  have hL2 := orderedLift_positivePartL2Path_memLp hD p F u hu L hL
  have hsame := orderedLift_positivePart_sameValue hD p F u G hGEq ℓ hℓv L hL
  have hmax (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0) :=
    (hsame t).trans (hL2.2.2 t)
  exact ⟨hsob.1,hsob.2,hmax⟩

/-- Scalar positive part is pointwise 1-Lipschitz and its induced L² map is a
contraction. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_contraction
    {n : ℕ} {D : Set (PParabolic.Space n)} :
    (∀ a b : ℝ, |max a 0 - max b 0| ≤ |a-b|) ∧
    (∀ a b : PParabolic.FunctionSpaces.ValueLp D, ‖Lp.posPart a - Lp.posPart b‖ ≤ ‖a-b‖) := by
  have hscalar : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a-b| := by
    intro a b
    by_cases ha : a ≤ 0
    · by_cases hb : b ≤ 0
      · simp [max_eq_right ha, max_eq_right hb]
      · have hbpos : 0 < b := lt_of_not_ge hb
        have h₁ : |0-b| = b := by
          rw [show (0 : ℝ) - b = -b by ring, abs_neg, abs_of_pos hbpos]
        have h₂ : |a-b| = b-a := by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_trans ha hbpos.le))]
          ring
        rw [max_eq_right ha, max_eq_left hbpos.le, h₁, h₂]
        linarith
    · have hapos : 0 < a := lt_of_not_ge ha
      by_cases hb : b ≤ 0
      · have h₁ : |a-0| = a := by simpa using abs_of_pos hapos
        have h₂ : |a-b| = a-b :=
          abs_of_nonneg (sub_nonneg.mpr (le_trans hb (le_of_lt hapos)))
        rw [max_eq_left hapos.le, max_eq_right hb, h₁, h₂]
        linarith
      · have hbpos : 0 < b := lt_of_not_ge hb
        rw [max_eq_left hapos.le, max_eq_left hbpos.le]
  refine ⟨hscalar, ?_⟩
  intro a b
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (Lp.posPart a) (Lp.posPart b),
    Lp.coeFn_sub a b, Lp.coeFn_posPart a, Lp.coeFn_posPart b] with
      x hsub hdiff ha hb
  rw [hsub, hdiff, Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, ha, hb]
  exact hscalar (a x) (b x)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_measurability_export
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (_hab : a < b)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0) :
    Continuous (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (p := p) (ho := hD)) ∧
    Continuous (MeasureTheory.Lp.posPart : PParabolic.FunctionSpaces.ValueLp D → PParabolic.FunctionSpaces.ValueLp D) ∧
    ∃ ℓ : ℝ → PParabolic.Sobolev p hD,
      Continuous ℓ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((ℓ t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => F.toFun (x,t.val))) ∧
      ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD,
        AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t, P t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) ∧
        (∀ t, (P t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0)) ∧
        ∃ C : ℝ, C = 1 ∧
          ∀ t, ‖P t‖ ≤ C * (‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ +
            ‖ℓ t.val‖) := by
  classical
  obtain ⟨G, hG, hGc, hGEq⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨ℓ, hℓ, hℓv, _hℓg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb G hG hGc
  obtain ⟨L, hL⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val)
  have hcore := Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_measurability_min
    hD p F u hu G hGEq ℓ hℓ hℓv L hL
  have hzero (t : PParabolic.FunctionSpaces.Evolution.Time a b) : P t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_zeroTrace_at_time hD hDb p F G hG hGc hGEq ℓ hℓv
      t (u t) (hboundary (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  let C : ℝ := 1
  have hbound (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖P t‖ ≤ C * (‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ + ‖ℓ t.val‖) := by
    calc
      ‖P t‖ ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t.val‖ :=
        Wiener.Resolutivity.Dirichlet.orderedLift_positivePartSobolev_norm_le p hD _
      _ ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ + ‖ℓ t.val‖ := norm_add_le _ _
      _ = C * (‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ + ‖ℓ t.val‖) := by simp [C]
  refine ⟨PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass, ?_⟩
  refine ⟨MeasureTheory.Lp.continuous_posPart, ℓ, hℓ, ?_⟩
  constructor
  · intro t
    have hGFEq : (fun x : PParabolic.Space n => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => F.toFun (x,t.val)) := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
      have ht : t.val ∈ Set.Icc a b := ⟨t.property.1.le, t.property.2.le⟩
      have hpoint := hGEq (x,t.val) ⟨subset_closure hxD,ht⟩
      exact hpoint.eq_of_nhds
    exact (hℓv t.val).trans hGFEq
  · refine ⟨P, ?_⟩
    refine ⟨hcore.1, ?_⟩
    refine ⟨hcore.2.1, ?_⟩
    refine ⟨hzero, ?_⟩
    refine ⟨hcore.2.2, ?_⟩
    exact ⟨C, rfl, hbound⟩



end Wiener.Resolutivity.Dirichlet
end
