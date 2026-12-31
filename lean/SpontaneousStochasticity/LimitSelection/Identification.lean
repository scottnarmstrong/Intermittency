module

public import SpontaneousStochasticity.LimitSelection.IterateConvergence
import SpontaneousStochasticity.LimitSelection.Measurability
import SpontaneousStochasticity.LimitSelection.TestError
import SpontaneousStochasticity.LimitSelection.ViscousIterate
import SpontaneousStochasticity.Pathtest.Family

/-! # Identification of every weak limit by large-cube iterates -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MarkovProcess MeasureTheory Pathtest Resolvent Set Topology Viscous
open scoped BoundedContinuousFunction Topology ZeroAtInfty

private noncomputable def selection_restrict_compact {d : ℕ} {U : Set (Vec d)}
    (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hU : tsupport f ⊆ U) : C₀(U, ℝ) := by
  refine ⟨f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩, ?_⟩
  have hc : IsCompact ((Subtype.val : U → Vec d) ⁻¹' tsupport f) := by
    apply IsInducing.isCompact_iff (f := (Subtype.val : U → Vec d)) IsInducing.subtypeVal |>.mpr
    rwa [image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hU)]
  apply tendsto_const_nhds.congr'
  filter_upwards [hc.compl_mem_cocompact] with x hx
  exact (image_eq_zero_of_notMem_tsupport hx).symm

variable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (h : Interfaces.Gridselect.killedResolventsConverge hd hg j)
  (ht : Interfaces.Tight.viscousTightFromCompacts hd hg j)

include h ht in
/-- Each weak limit along vanishing viscosities and converging starts has
the Laplace-test identification in `sections/08-limit.tex:35–38,54–58`.
The approximation depends only on the limiting start and the tests. -/
theorem selection_identification_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {nu : ι → Ioi (0 : ℝ)}
    {start : ι → Vec d} {x : Vec d} {P : PathLaw d}
    (hnu : Tendsto (fun n => (nu n : ℝ)) l (𝓝 0)) (hx : Tendsto start l (𝓝 x))
    (hP : Tendsto (fun n => livePathLawFor hd hg j (nu n) (start n)) l (𝓝 P))
    (k : ℕ+) (lam : Fin k.val → Ioi (0 : ℝ))
    (f : Fin k.val → Vec d →ᵇ ℝ) (hf : ∀ i, HasCompactSupport (f i)) :
    let eligible : Set ℕ+ :=
      {M | x ∈ triadicCube d M ∧ (∀ i, tsupport (f i : Vec d → ℝ) ⊆ triadicCube d M)}
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    let Q (M : eligible) := openCube (0 : Vec d) ((3 : ℝ) ^ M.1.val)
    let first : Fin k.val := ⟨0, k.pos⟩
    ∃ u : (M : eligible) → C(closure (Q M : Set (Vec d)), ℝ),
      (∀ M : eligible,
        ∃ load : Fin k.val → KilledBoundedLoad (Q M),
          (∀ i, (load i).1 =ᵐ[volume.restrict (Q M)] (f i : Vec d → ℝ)) ∧
          Interfaces.Closed.isClosedCubeIterateLimit hd hg j false 0 (pow_pos zero_lt_three M.1.val)
            (lam first) (load first) (List.ofFn (fun i => (lam i, load i))).tail (u M)) ∧
      Tendsto (fun M => u M ⟨x, subset_closure M.2.1⟩) (comap Subtype.val atTop)
        (𝓝 (∫ w, pathTest (fun i => (lam i).1) f w ∂P.toMeasure)) := by
  classical
  obtain ⟨n, hn⟩ := k
  cases n with
  | zero => omega
  | succ n =>
    intro eligible Q first
    change Fin (n + 1) → Ioi (0 : ℝ) at lam
    change Fin (n + 1) → Vec d →ᵇ ℝ at f
    let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    let g (M : eligible) (i : Fin (n + 1)) : C₀(triadicCube d M.1, ℝ) :=
      selection_restrict_compact (f i) (hf i) (M.2.2 i)
    let load (M : eligible) (i : Fin (n + 1)) : KilledBoundedLoad (Q M) :=
      selectionCubeLoad 0 (3 ^ M.1.val) (g M i).toBCF
    let tail (M : eligible) := List.ofFn fun i : Fin n => (lam i.succ, g M i.succ)
    let u (M : eligible) : C(closure (Q M), ℝ) :=
      (selectionZeroIterate hd hg j h M.1 (lam 0) (g M 0) (tail M)).1
    have hload (M : eligible) (i : Fin (n + 1)) :
        (load M i).1 =ᵐ[volume.restrict (Q M)] (f i : Vec d → ℝ) := by
      filter_upwards [selectionCubeLoad_ae 0 (3 ^ M.1.val) (g M i).toBCF,
        ae_restrict_mem (μ := volume) (triadicCube d M.1).isOpen.measurableSet] with y hy hyQ
      exact hy.trans ((extendCubeDatum_apply _ _ _).trans (dite_eq_left hyQ))
    have hu (M : eligible) : Interfaces.Closed.isClosedCubeIterateLimit hd hg j false 0
        (pow_pos zero_lt_three M.1.val) (lam 0) (load M 0)
        (List.ofFn fun i : Fin n => (lam i.succ, load M i.succ)) (u M) := by
      have htail : (tail M).map (fun p => (p.1, selectionCubeLoad 0 (3 ^ M.1.val) p.2.toBCF)) =
          List.ofFn (fun i : Fin n => (lam i.succ, load M i.succ)) := by
        exact List.map_ofFn.trans rfl
      rw [← htail]
      exact selectionZeroIterate_isClosedCubeIterateLimit hd hg j h M.1 (lam 0) (g M 0) (tail M)
    refine ⟨u, fun M => ⟨load M, hload M, ?_⟩, ?_⟩
    · change Interfaces.Closed.isClosedCubeIterateLimit hd hg j false 0
        (pow_pos zero_lt_three M.1.val) (lam 0) (load M 0)
          (List.ofFn (fun i : Fin (n + 1) => (lam i, load M i))).tail (u M)
      simpa only [List.ofFn_succ, List.tail_cons] using hu M
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    have hstart : ∀ᶠ a in l, start a ∈ K := hx hKx
    have hνsmall : ∀ᶠ a in l, (nu a : ℝ) ≤ 1 :=
      (hnu.eventually_lt tendsto_const_nhds (by norm_num : (0 : ℝ) < 1)).mono fun _ ha => ha.le
    let B := pathTestBCF (fun i => (lam i : ℝ)) (fun i => (lam i).property) f
    have hwhole := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) B
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have herror := eventually_selectionCube_test_error hd hg j ht hK lam f (half_pos hε)
    filter_upwards [tendsto_comap.eventually herror,
      tendsto_comap.eventually (eventually_subset_selectionCube hK)] with M hM hKM
    let xm : closure (Q M) := ⟨x, subset_closure M.2.1⟩
    let y (a : ι) : closure (Q M) :=
      if hy : start a ∈ Q M then ⟨start a, subset_closure hy⟩ else xm
    have hy : Tendsto y l (𝓝 xm) := by
      apply tendsto_subtype_rng.mpr
      refine hx.congr' ?_
      filter_upwards [hstart] with a ha
      have hyQ : start a ∈ Q M := hKM ha
      simp only [y, dite_eq_left hyQ]
    let V (a : ι) : C(closure (Q M), ℝ) := killedIteratedResolventRep hd hg j 0 (pow_pos zero_lt_three M.1.val)
      (nu a) (lam 0) (load M 0) (List.ofFn fun i : Fin n => (lam i.succ, load M i.succ))
    have hV : Tendsto V l (𝓝 (u M)) :=
      (hu M).1.comp (tendsto_selection_viscosity hnu)
    let : CompactSpace (closure (Q M)) := isCompact_iff_compactSpace.mp
      (killed_openCube_domain (0 : Vec d) (3 ^ M.1.val)).isBoundedDomain.isBounded.isCompact_closure
    have hEval : Continuous (fun p : C(closure (Q M), ℝ) × closure (Q M) => p.1 p.2) :=
      continuous_eval
    have hvalue : Tendsto (fun a => V a (y a)) l (𝓝 (u M xm)) :=
      (hEval.tendsto _).comp (hV.prodMk_nhds hy)
    have hbound : ∀ᶠ a in l,
        |(∫ w, B w ∂(livePathLawFor hd hg j (nu a) (start a)).toMeasure) -
          V a (y a)| ≤ ε / 2 := by
      filter_upwards [hstart, hνsmall] with a ha hν
      have hyQ : start a ∈ Q M := hKM ha
      have he := integral_killedPathTest_eq_selectionIterate hd hg j (nu a) 0
        (pow_pos zero_lt_three M.1.val)
        (livePathLawFor_isViscousPathFamily hd hg j (nu a)) hyQ lam f (load M) (hload M)
      have heval : (∫ w, viscousPathTest (Q M) lam f w
          ∂(livePathLawFor hd hg j (nu a) (start a)).toMeasure) = V a (y a) := by
        simpa only [V, y, dite_eq_left hyQ] using he
      rw [← heval]
      exact hM (nu a) hν (start a) ha
    have hb := le_of_tendsto (hwhole.sub hvalue).abs hbound
    rw [Real.dist_eq, abs_sub_comm]
    exact hb.trans_lt (half_lt_self hε)

end SpontaneousStochasticity.LimitSelection
