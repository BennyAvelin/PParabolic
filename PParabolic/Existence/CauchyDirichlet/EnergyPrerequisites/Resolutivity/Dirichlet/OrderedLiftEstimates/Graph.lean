/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Trace
public import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! The source positive-part path in the mixed zero-trace/L2 graph. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NAG_Graph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NS_Graph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_CS_Graph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem orderedLift_positivePart_value_identification
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hD : IsOpen D) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (P : PParabolic.Sobolev p hD)
    (hP : (P.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((u t).val.snd x + F.toFun (x,t.val)) 0))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[
      volume.restrict D] (fun x => F.toFun (x,t.val))) :
    (P.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) : PParabolic.Space n → ℝ) := by
  have hpos := Lp.coeFn_posPart
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)
  have hadd := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (L.interior t)
  filter_upwards [hP, hL, hpos, hadd] with x hp hLx hposx haddx
  have hsrc : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) : PParabolic.Space n → ℝ) x = (u t).val.snd x := rfl
  have hLx' : (L.interior t : PParabolic.FunctionSpaces.ValueLp D) x = F.toFun (x,t.val) := by
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hLx
  calc
    (P.val.fst : PParabolic.Space n → ℝ) x = max ((u t).val.snd x + F.toFun (x,t.val)) 0 := hp
    _ = max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) : PParabolic.Space n → ℝ) x +
          (L.interior t : PParabolic.FunctionSpaces.ValueLp D) x) 0 := by rw [← hsrc, ← hLx']
    _ = max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t : PParabolic.FunctionSpaces.ValueLp D) x) 0 :=
      congrArg (fun r : ℝ => max r 0) haddx.symm
    _ = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) : PParabolic.Space n → ℝ) x :=
      hposx.symm

private theorem orderedLift_positivePart_graph_norm
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (zplus : PParabolic.MixedGraph p hD) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD) (q : PParabolic.FunctionSpaces.ValueLp D)
    (hz : zplus.val = WithLp.toLp 1 (z,q)) (r : ℝ) (hr : ‖z‖ = r) :
    ‖zplus‖ = r + ‖q‖ := by
  calc
    ‖zplus‖ = ‖zplus.val‖ := rfl
    _ = ‖WithLp.toLp 1 (z,q)‖ := congrArg norm hz
    _ = ‖z‖ + ‖q‖ := by
      rw [WithLp.prod_norm_eq_of_L1]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    _ = r + ‖q‖ := by rw [hr]

private theorem orderedLift_positivePart_sum_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent) (hD : IsOpen D)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have huq := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).comp_memLp' hu
  have hLsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => L.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := L.continuous_interior.aestronglyMeasurable
  let C : ℝ := ‖L‖
  have hLbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖L.interior t‖ ≤ C := by
    filter_upwards with t
    change ‖L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ ‖L‖
    exact ContinuousMap.norm_coe_le_norm L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hLmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => L.interior t) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.of_bound hLsm C hLbound
  exact huq.add hLmem

private theorem orderedLift_positivePart_norm_le
    {n : ℕ} {D : Set (PParabolic.Space n)} (v : PParabolic.FunctionSpaces.ValueLp D) :
    ‖Lp.posPart v‖ ≤ ‖v‖ := by
  change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
    (max_eq_right le_rfl) v‖ ≤ ‖v‖
  simpa using LipschitzWith.norm_compLp_le
    MeasureTheory.Lp.lipschitzWith_pos_part (max_eq_right le_rfl) v

private theorem orderedLift_positivePart_value_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D)
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Lp.posPart (f t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Lp.posPart (f t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Lp.continuous_posPart.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact hf.of_le hsm (Filter.Eventually.of_forall fun t =>
    orderedLift_positivePart_norm_le (f t))

private theorem orderedLift_positivePart_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent) (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hnorm : ∀ t, ‖f t‖ = ‖P t‖ + ‖q t‖) :
    MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hmajor : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ‖P t‖ + ‖q t‖)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hP.norm.add hq.norm
  exact hmajor.of_le hf (Filter.Eventually.of_forall fun t => by
    rw [hnorm]
    exact le_abs_self _)

private theorem orderedLift_source_graph_norm_components
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (u : PParabolic.MixedGraph p hD) :
    ‖u‖ = ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD u‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u‖ := by
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD u]
  rfl

/-- The ordered positive part is represented by one mixed-graph path, using
its zero-trace Sobolev value and the same source L2 lift. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_graph_export
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hn : 1 ≤ n) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hab : a < b)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => F.toFun (x,t.val))) :
    ∃ zplus : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      ∃ ℓ : ℝ → PParabolic.Sobolev p hD,
        MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        AEStronglyMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (zplus t).val.snd =
            Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
        Continuous ℓ ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          ((ℓ t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => F.toFun (x,t.val))) ∧
        ∃ C : ℝ, C = 1 ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zplus t)‖ +
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)‖ ≤
                C * (‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖) := by
  classical
  let _ : MeasurableSpace (PParabolic.FunctionSpaces.SobolevLpPair p D) := borel _
  let _ : BorelSpace (PParabolic.FunctionSpaces.SobolevLpPair p D) := ⟨rfl⟩
  let _ : MeasurableSpace (PParabolic.Sobolev p hD) := borel _
  let _ : BorelSpace (PParabolic.Sobolev p hD) := ⟨rfl⟩
  let _ : MeasurableSpace (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := borel _
  let _ : BorelSpace (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := ⟨rfl⟩
  let _ : BorelSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) :=
    (MeasurableEmbedding.subtype_coe
      (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p hD).measurableSet).borelSpace
        (show Topology.IsInducing (Subtype.val : PParabolic.FunctionSpaces.ZeroTraceClass p hD → PParabolic.FunctionSpaces.SobolevLpPair p D) from ⟨rfl⟩)
  let _ : BorelSpace (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :=
    (MeasurableEmbedding.subtype_coe
      (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).measurableSet).borelSpace
        (show Topology.IsInducing (Subtype.val : PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD → PParabolic.Sobolev p hD) from ⟨rfl⟩)
  let _ : Fact (p.q ≠ ⊤) := ⟨p.q_lt_top.ne⟩
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := inferInstance
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) := inferInstance
  let _ : TopologicalSpace.SeparableSpace
      (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) := Submodule.normedSpace _
  let e : PParabolic.FunctionSpaces.ZeroTraceClass p hD ≃ₗᵢ[ℝ] PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    { toFun := fun z => ⟨PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD z, z.property⟩
      invFun := fun z => ⟨z.val.val,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  let _ : SecondCountableTopology (PParabolic.FunctionSpaces.ZeroTraceClass p hD) :=
    Homeomorph.secondCountableTopology e.toHomeomorph
  let _ : SecondCountableTopology (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) := inferInstance
  let _ : SecondCountableTopology
      (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := inferInstance
  let _ : BorelSpace (PParabolic.MixedGraph p hD) :=
    (MeasurableEmbedding.subtype_coe
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_isClosed p hD).measurableSet).borelSpace
        (show Topology.IsInducing (Subtype.val : PParabolic.MixedGraph p hD →
          WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) from ⟨rfl⟩)
  let _ : TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space hn p hD hDb).2.1
  let _ : SecondCountableTopology (PParabolic.MixedGraph p hD) := inferInstance
  let measured :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_measurability_export hD hDb hab p F u hu hboundary
  let liftData := measured.2.2
  let ℓ : ℝ → PParabolic.Sobolev p hD := liftData.choose
  have liftProps := liftData.choose_spec
  have hℓ := liftProps.1
  have hℓv := liftProps.2.1
  let pathData := liftProps.2.2
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := pathData.choose
  have pathProps := pathData.choose_spec
  have hPsm := pathProps.1
  have hPmem := pathProps.2.1
  have hPzero := pathProps.2.2.1
  have hPvalue := pathProps.2.2.2.1
  let boundData := pathProps.2.2.2.2
  let C : ℝ := boundData.choose
  have boundProps := boundData.choose_spec
  have hC := boundProps.1
  have hPbound := boundProps.2
  let zsub : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t =>
    e.symm ⟨P t, hPzero t⟩
  have hzsubA : AEMeasurable zsub (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hcod : AEMeasurable
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ⟨P t, hPzero t⟩ :
          PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
      hPsm.aemeasurable.subtype_mk (hfs := fun t => hPzero t)
    exact e.symm.continuous.measurable.comp_aemeasurable hcod
  have hzsubSm : AEStronglyMeasurable zsub (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hzsubA.aestronglyMeasurable
  let qpath : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)
  have huvalSm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  have hLsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => L.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    L.continuous_interior.aestronglyMeasurable
  have hqsm : AEStronglyMeasurable qpath (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Lp.continuous_posPart.comp_aestronglyMeasurable (huvalSm.add hLsm)
  have hqvalue (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ((P t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qpath t : PParabolic.Space n → ℝ) := by
    exact Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_value_identification hD p F u t (P t)
      (hPvalue t) L (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hgraph (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (WithLp.toLp 1 (zsub t, qpath t) :
        WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) ∈ PParabolic.MixedGraph p hD := by
    change ((zsub t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qpath t : PParabolic.Space n → ℝ)
    have hzv : ((zsub t).val.fst : PParabolic.Space n → ℝ) = (P t).val.fst := rfl
    exact hzv ▸ hqvalue t
  let raw : PParabolic.FunctionSpaces.Evolution.Time a b →
      WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) := fun t => WithLp.toLp 1 (zsub t, qpath t)
  let zplus : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD :=
    Set.codRestrict raw (PParabolic.MixedGraph p hD) (fun t => hgraph t)
  have hrawsm : AEStronglyMeasurable raw (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hpair := hzsubSm.prodMk hqsm
    have hcont : Continuous (fun z : PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D => WithLp.toLp 1 z) := by
      fun_prop
    exact hcont.comp_aestronglyMeasurable hpair
  have hzplus : AEStronglyMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hcod : AEMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      exact hrawsm.aemeasurable.subtype_mk (hfs := fun t => hgraph t)
    exact hcod.aestronglyMeasurable
  have hqmemInput := Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_sum_memLp p hD u hu L
  have hqmem := Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_value_memLp p
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)
    hqmemInput
  have hmajor : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ‖P t‖ + ‖qpath t‖)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hPmem.norm.add hqmem.norm
  have hnorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖zplus t‖ = ‖P t‖ + ‖qpath t‖ := by
    have he : ‖zsub t‖ = ‖P t‖ := by
      change ‖e.symm ⟨P t, hPzero t⟩‖ = ‖P t‖
      rw [e.symm.norm_map]
      rfl
    exact Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_graph_norm p hD (zplus t) (zsub t) (qpath t)
      (by rfl) ‖P t‖ he
  have hqnorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖qpath t‖ ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)‖ + ‖L.interior t‖ := by
    dsimp only [qpath]
    calc
      ‖Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)‖ ≤
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t‖ :=
        Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_norm_le _
      _ ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)‖ + ‖L.interior t‖ := norm_add_le _ _
  have hPnorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖P t‖ ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ + ‖ℓ t.val‖ := by
    simpa only [hC, one_mul] using hPbound t
  have hsourceNorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖u t‖ = ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)‖ :=
    Wiener.Resolutivity.Dirichlet.orderedLift_source_graph_norm_components p hD (u t)
  have hgraphBound (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖zplus t‖ ≤ ‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖ := by
    rw [hnorm t]
    calc
      ‖P t‖ + ‖qpath t‖ ≤
          (‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ + ‖ℓ t.val‖) +
            (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)‖ + ‖L.interior t‖) :=
        add_le_add (hPnorm t) (hqnorm t)
      _ = ‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖ := by
        calc
          _ = (‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)‖ +
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)‖) +
                ‖ℓ t.val‖ + ‖L.interior t‖ := by ring
          _ = ‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖ :=
            congrArg (fun x : ℝ => x + ‖ℓ t.val‖ + ‖L.interior t‖)
              (hsourceNorm t).symm
  have hgraphComponents (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zplus t)‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)‖ ≤
          ‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖ := by
    calc
      _ = ‖zplus t‖ := (Wiener.Resolutivity.Dirichlet.orderedLift_source_graph_norm_components p hD (zplus t)).symm
      _ ≤ ‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖ := hgraphBound t
  have hzmem := Wiener.Resolutivity.Dirichlet.orderedLift_positivePart_memLp p hD zplus hzplus P hPmem qpath hqmem hnorm
  refine ⟨zplus, ℓ, hzmem, hzplus, ?_, hℓ, hℓv, 1, rfl, ?_⟩
  · intro t
    change (raw t).snd = _
    rfl
  · intro t
    simpa only [one_mul] using hgraphComponents t

end Wiener.Resolutivity.Dirichlet
end
