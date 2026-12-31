module

public import MatrixChaos.Spectra.Addresses.TriadicMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
import MatrixChaos.Spectra.Addresses.Radii
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Dimension.Local

/-! # Deterministic lower bound from summable bad addresses

This is the deterministic conclusion of Step 4 of Lemma 12.9
(sections/12-spectra.tex:163). The cell masses are fixed, finite and consistent under
subdivision. Summability is needed separately at every positive rational tolerance.
-/

public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra.Addresses

private theorem coe_le_of_forall_rat_sub {a : ℝ} {b : EReal}
    (h : ∀ δ : ℚ, 0 < δ → ((a - δ : ℝ) : EReal) ≤ b) : (a : EReal) ≤ b := by
  by_contra! hlt
  obtain ⟨x, hx, hxa⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn (sub_pos.2 (EReal.coe_lt_coe_iff.1 hxa))
  exact hx.not_ge ((EReal.coe_lt_coe_iff.2 (lt_sub_comm.1 hδ')).le.trans
    (h δ (by exact_mod_cast hδ)))

private theorem le_coe_of_forall_rat_add {a : ℝ} {b : EReal}
    (h : ∀ δ : ℚ, 0 < δ → b ≤ ((a + δ : ℝ) : EReal)) : b ≤ (a : EReal) := by
  by_contra! hlt
  obtain ⟨x, hax, hx⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn (sub_pos.2 (EReal.coe_lt_coe_iff.1 hax))
  exact hx.not_ge ((h δ (by exact_mod_cast hδ)).trans
    (EReal.coe_lt_coe_iff.2 (by linarith)).le)

private theorem eventually_small_iff_exists_rat {P : ℝ → Prop} :
    (∀ᶠ ρ in 𝓝[>] (0 : ℝ), P ρ) ↔
      ∃ q : {q : ℚ // 0 < q}, ∀ ρ ∈ Ioo (0 : ℝ) (q.val : ℝ), P ρ := by
  rw [(nhdsGT_basis _).eventually_iff]
  constructor
  · rintro ⟨R, hR, h⟩
    obtain ⟨q, hq, hqR⟩ := exists_rat_btwn hR
    exact ⟨⟨q, by exact_mod_cast hq⟩, fun _ hρ => h ⟨hρ.1, hρ.2.trans hqR⟩⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by exact_mod_cast q.property, fun _ hρ => hq _ hρ⟩

private abbrev PositiveRat := {q : ℚ // 0 < q}

private theorem measurableSet_eventually_small {X : Type*} [MeasurableSpace X]
    (P : X → ℝ → Prop)
    (h : ∀ q : PositiveRat, MeasurableSet {x | ∀ ρ ∈ Ioo (0 : ℝ) (q.val : ℝ), P x ρ}) :
    MeasurableSet {x | ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P x ρ} := by
  have he : {x | ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P x ρ} =
      ⋃ q : PositiveRat, {x | ∀ ρ ∈ Ioo (0 : ℝ) (q.val : ℝ), P x ρ} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    exact eventually_small_iff_exists_rat
  rw [he]
  exact MeasurableSet.iUnion h

private theorem measurableSet_lowerLocalDim_ge {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (α : ℝ) : MeasurableSet {x | (α : EReal) ≤ lowerLocalDim μ x} := by
  let L (δ : PositiveRat) := {x | ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    μ (ball x ρ) ≤ ENNReal.ofReal ρ ^ (α - (δ.val : ℝ))}
  have he : {x | (α : EReal) ≤ lowerLocalDim μ x} = ⋂ δ, L δ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, L]
    refine ⟨fun h δ => ?_, fun h => ?_⟩
    · have hδ : 0 < (δ.val : ℝ) := by exact_mod_cast δ.property
      exact eventually_ballMass_le_rpow ((EReal.coe_lt_coe_iff.2 (sub_lt_self α hδ)).trans_le h)
    · apply coe_le_of_forall_rat_sub
      intro δ hδ
      exact le_lowerLocalDim_of_eventually_ballMass_le (h ⟨δ, hδ⟩)
  rw [he]
  exact MeasurableSet.iInter fun δ => measurableSet_eventually_small _
    (fun q => (isClosed_ballMass_le_rpow μ (α - (δ.val : ℝ)) q.val).measurableSet)

private theorem measurableSet_upperLocalDim_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (α : ℝ) : MeasurableSet {x | upperLocalDim μ x ≤ (α : EReal)} := by
  let U (δ : PositiveRat) := {x | ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    ENNReal.ofReal ρ ^ (α + (δ.val : ℝ)) ≤ μ (ball x ρ)}
  have he : {x | upperLocalDim μ x ≤ (α : EReal)} = ⋂ δ, U δ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, U]
    refine ⟨fun h δ => ?_, fun h => ?_⟩
    · have hδ : 0 < (δ.val : ℝ) := by exact_mod_cast δ.property
      exact eventually_rpow_le_ballMass (h.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right α hδ)))
    · apply le_coe_of_forall_rat_add
      intro δ hδ
      exact upperLocalDim_le_of_eventually_rpow_le_ballMass (h ⟨δ, hδ⟩)
  rw [he]
  exact MeasurableSet.iInter fun δ => measurableSet_eventually_small _
    (fun q => (isClosed_rpow_le_ballMass μ (α + (δ.val : ℝ)) q.val).measurableSet)

private theorem exactLevelSet_isBorel {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (α : ℝ) {V : Set X} (hV : IsOpen V) :
    MeasurableSet (exactLevelSet μ α V hV) := by
  have he : exactLevelSet μ α V hV = V ∩
      ({x | (α : EReal) ≤ lowerLocalDim μ x} ∩ {x | upperLocalDim μ x ≤ (α : EReal)}) := by
    ext x
    simp only [exactLevelSet, mem_ofPred_eq, mem_inter_iff]
    refine and_congr_right fun _ => ⟨fun ⟨hl, hu⟩ => ⟨hl.ge, hu.le⟩, fun ⟨hl, hu⟩ => ?_⟩
    have hlu : lowerLocalDim μ x ≤ upperLocalDim μ x := liminf_le_limsup
    exact ⟨le_antisymm (hlu.trans hu) hl, le_antisymm hu (hl.trans hlu)⟩
  rw [he]
  exact hV.measurableSet.inter ((measurableSet_lowerLocalDim_ge μ α).inter
    (measurableSet_upperLocalDim_le μ α))

open Classical in
/-- The good-address estimates for `μ(Q)`, `μ(3Q)` and the triple-neighbor mass imply
the lower bound of Lemma 12.9 on every open set containing the root. -/
theorem hausdorffDim_exactLevelSet_of_summable_addressMass {d : ℕ} (hd : 0 < d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {α I : ℝ} (hI : I < d)
    {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hroot : closedCube a r hr ⊆ V)
    (mass : ∀ n, TriadicIndex d n → ℝ≥0)
    (consistent : ∀ n k, ∑ j, mass (n + 1) (triadicChildren d n (k, j)) = mass n k)
    (hpos : 0 < mass 0 default) :
    let bad (δ : ℚ) (n : ℕ) := Finset.univ.filter fun k : TriadicIndex d n =>
      let u := r / 3 ^ n
      ¬ (ENNReal.ofReal u ^ (α + (δ : ℝ)) ≤ μ (triadicCell a hr n k) ∧
        μ (tripleCube (a + WithLp.toLp 2 (fun i => u * (k i : ℝ))) u (by dsimp [u]; positivity)) ≤
          ENNReal.ofReal u ^ (α - (δ : ℝ)) ∧
        (∑ j ∈ triadicNeighbors n k, (mass n j : ℝ≥0∞)) ≤ ENNReal.ofReal u ^ ((d : ℝ) - I - (δ : ℝ)))
    (∀ δ : ℚ, 0 < δ → (∑' n, ∑ k ∈ bad δ n, (mass n k : ℝ≥0∞)) ≠ ⊤) →
      (((d : ℝ) - I : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet μ α V hV) := by
  intro bad hbad
  let p := addressPoint consistent (triadicCenter a r)
  let π := addressMeasure consistent (triadicCenter a r)
  let intervalLaw := addressVolume (mass 0 default)
  obtain ⟨hmeas, hmem⟩ := triadicAddress_spec (a := a) consistent hr
  have hpV (t : Ico (0 : ℝ) (mass 0 default : ℝ)) : p t ∈ V := by
    apply hroot
    simpa only [triadicCell_zero] using hmem t 0
  have hgood : ∀ᵐ t ∂intervalLaw, ∀ δ : PositiveRat, ∀ᶠ n in atTop, addressIndex consistent n t ∉ bad δ.val n :=
    ae_all_iff.2 fun δ => ae_addressIndex_eventually_good consistent (bad δ.val) (hbad δ.val δ.property)
  let E := exactLevelSet μ α V hV
  have hE : MeasurableSet E := exactLevelSet_isBorel μ α hV
  have hae : ∀ᵐ t ∂intervalLaw, p t ∈ E ∧
      (((d : ℝ) - I : ℝ) : EReal) ≤ lowerLocalDim π (p t) := by
    filter_upwards [hgood] with t ht
    let x := p t
    let k (n : ℕ) := addressIndex consistent n t
    let D : ℝ := 2 * Real.sqrt d
    have hD : 0 < D := mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast hd))
    have hb (δ : ℚ) (hδ : 0 < δ) :
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (r / 3 ^ n) ^ (α + (δ : ℝ)) ≤ μ (ball x ((D * r) / 3 ^ n)) ∧
          μ (ball x (r / 3 ^ n)) ≤ ENNReal.ofReal (r / 3 ^ n) ^ (α - (δ : ℝ)) ∧
          π (ball x (r / 3 ^ n)) ≤ ENNReal.ofReal (r / 3 ^ n) ^ ((d : ℝ) - I - (δ : ℝ)) := by
      filter_upwards [ht ⟨δ, hδ⟩] with n hn
      have hgood' := not_not.mp (fun h => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      have hx : x ∈ triadicCell a hr n (k n) := hmem t n
      have hsub : triadicCell a hr n (k n) ⊆ ball x ((D * r) / 3 ^ n) := by
        intro y hy
        refine mem_ball.2 ((dist_le_triadicCell_side_diagonal hy hx).trans_lt ?_)
        rw [mul_div_assoc]
        have hdiag : 0 < Real.sqrt (d : ℝ) * (r / 3 ^ n) := by
          exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) (by positivity)
        dsimp [D]
        linarith only [hdiag]
      exact ⟨hgood'.1.trans (measure_mono hsub),
        (measure_mono (ball_subset_tripleCube_of_mem_triadicCell hx)).trans hgood'.2.1,
        (triadicAddress_ballMass_le_neighbors consistent hr hx).trans hgood'.2.2⟩
    have hl := coe_le_of_forall_rat_sub fun δ hδ =>
      le_lowerLocalDim_of_triadic hr ((hb δ hδ).mono fun _ hn => hn.2.1)
    have hu := le_coe_of_forall_rat_add fun δ hδ =>
      upperLocalDim_le_of_scaled_triadic hr hD ((hb δ hδ).mono fun _ hn => hn.1)
    have hlu : lowerLocalDim μ x ≤ upperLocalDim μ x := liminf_le_limsup
    refine ⟨⟨hpV t, le_antisymm (hlu.trans hu) hl, le_antisymm hu (hl.trans hlu)⟩, ?_⟩
    exact coe_le_of_forall_rat_sub fun δ hδ =>
      le_lowerLocalDim_of_triadic hr ((hb δ hδ).mono fun _ hn => hn.2.2)
  by_contra! hdim
  have hdim' : max 0 (hausdorffDim E) < (((d : ℝ) - I : ℝ) : EReal) :=
    max_lt (EReal.coe_pos.2 (sub_pos.2 hI)) hdim
  obtain ⟨s, hsE, hsD⟩ := EReal.exists_between_coe_real hdim'
  have hs : 0 ≤ s := EReal.coe_nonneg.1 ((le_max_left _ _).trans hsE.le)
  let G (q : PositiveRat) := E ∩ {x | ∀ ρ ∈ Ioo (0 : ℝ) (q.val : ℝ),
    π (ball x ρ) ≤ ENNReal.ofReal ρ ^ s}
  have hG (q : PositiveRat) : MeasurableSet (G q) :=
    hE.inter (isClosed_ballMass_le_rpow π s q.val).measurableSet
  have hUnion : 0 < π (⋃ q, G q) := by
    rw [addressMeasure_apply hmeas (MeasurableSet.iUnion hG)]
    have he : intervalLaw (p ⁻¹' ⋃ q, G q) = intervalLaw univ := by
      apply measure_congr
      filter_upwards [hae] with t ht
      obtain ⟨q, hq⟩ := eventually_small_iff_exists_rat.1
        (eventually_ballMass_le_rpow (hsD.trans_le ht.2))
      have htq : p t ∈ G q := ⟨ht.1, hq⟩
      change (p t ∈ ⋃ q, G q) = (t ∈ univ)
      exact propext (iff_of_true (mem_iUnion.2 ⟨q, htq⟩) (mem_univ t))
    rw [he, addressVolume_univ]
    exact ENNReal.coe_pos.2 hpos
  obtain ⟨q, hq⟩ := exists_measure_pos_of_not_measure_iUnion_null hUnion.ne'
  have hbound := le_hausdorffDim_of_ballMass_le (hG q) hq hs
    (show 0 < (q.val : ℝ) by exact_mod_cast q.property) (fun _ hx => hx.2)
  exact ((le_max_right _ _).trans_lt hsE).not_ge
    (hbound.trans (hausdorffDim_mono inter_subset_left))

end MatrixChaos.Spectra.Addresses
