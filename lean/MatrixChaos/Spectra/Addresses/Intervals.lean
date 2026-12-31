module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Interval.Set.Union

/-! # Interval realization of consistent cell masses

At each node, consecutive half-open intervals subdivide its interval in a fixed order
of its children. The interval of length equal to the root mass carries the address law
in Step 4 of Lemma 12.9 (sections/12-spectra.tex:163).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra.Addresses

variable {ι : ℕ → Type*} {b : ℕ} [NeZero b]
variable (children : ∀ n, ι n × Fin b ≃ ι (n + 1)) (mass : ∀ n, ι n → ℝ≥0)

private noncomputable def prefixMass (w : Fin b → ℝ≥0) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (w (Fin.ofNat b j) : ℝ)

private theorem prefixMass_succ (w : Fin b → ℝ≥0) (j : Fin b) :
    prefixMass w (j.val + 1) = prefixMass w j.val + (w j : ℝ) := by
  rw [prefixMass, Finset.sum_range_succ]
  have he : Fin.ofNat b j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [he, prefixMass]

private theorem prefixMass_mono (w : Fin b → ℝ≥0) : Monotone (prefixMass w) := by
  intro j k hjk
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun _ _ _ => NNReal.coe_nonneg _)

private theorem prefixMass_end (w : Fin b → ℝ≥0) :
    prefixMass w b = ((∑ j, w j : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_sum, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have he : Fin.ofNat b j = ⟨j, Finset.mem_range.1 hj⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (Finset.mem_range.1 hj))
  rw [he, dite_eq_left (Finset.mem_range.1 hj)]

private noncomputable def leftEndpoint : ∀ n, ι n → ℝ
  | 0, _ => 0
  | n + 1, i =>
    let p := (children n).symm i
    leftEndpoint n p.1 + prefixMass (fun j => mass (n + 1) (children n (p.1, j))) p.2.val

/-- The half-open interval assigned to a node by lexicographic subdivision. -/
noncomputable def addressInterval (n : ℕ) (i : ι n) : Set ℝ :=
  Ico (leftEndpoint children mass n i) (leftEndpoint children mass n i + mass n i)

private theorem leftEndpoint_child (n : ℕ) (i : ι n) (j : Fin b) :
    leftEndpoint children mass (n + 1) (children n (i, j)) =
      leftEndpoint children mass n i +
        prefixMass (fun k => mass (n + 1) (children n (i, k))) j.val := by
  rw [leftEndpoint, Equiv.symm_apply_apply]

private theorem addressInterval_child (n : ℕ) (i : ι n) (j : Fin b) :
    addressInterval children mass (n + 1) (children n (i, j)) =
      Ico (leftEndpoint children mass n i +
          prefixMass (fun k => mass (n + 1) (children n (i, k))) j.val)
        (leftEndpoint children mass n i +
          prefixMass (fun k => mass (n + 1) (children n (i, k))) (j.val + 1)) := by
  rw [addressInterval, leftEndpoint_child, prefixMass_succ, add_assoc]

variable {children mass}
variable (consistent : ∀ n i, ∑ j, mass (n + 1) (children n (i, j)) = mass n i)

include consistent in
private theorem addressInterval_child_subset (n : ℕ) (i : ι n) (j : Fin b) :
    addressInterval children mass (n + 1) (children n (i, j)) ⊆ addressInterval children mass n i := by
  rw [addressInterval_child, addressInterval]
  apply Ico_subset_Ico
  · have h := prefixMass_mono (fun k => mass (n + 1) (children n (i, k))) (Nat.zero_le j.val)
    exact le_add_of_nonneg_right (by simpa [prefixMass] using h)
  · gcongr
    rw [← consistent n i, ← prefixMass_end]
    exact prefixMass_mono _ j.isLt

include consistent in
private theorem addressInterval_child_cover (n : ℕ) (i : ι n) :
    addressInterval children mass n i ⊆ ⋃ j, addressInterval children mass (n + 1) (children n (i, j)) := by
  let endpoint k := leftEndpoint children mass n i +
    prefixMass (fun j => mass (n + 1) (children n (i, j))) k
  have h₀ : endpoint 0 = leftEndpoint children mass n i := by simp [endpoint, prefixMass]
  have hb : endpoint b = leftEndpoint children mass n i + mass n i := by
    dsimp [endpoint]
    rw [prefixMass_end, consistent]
  intro t ht
  have ht' : t ∈ Ico (endpoint 0) (endpoint b) := by rwa [h₀, hb]
  obtain ⟨j, hj⟩ := mem_iUnion.1 (Ico_subset_biUnion_Ico b endpoint ht')
  obtain ⟨hjb, hmem⟩ := mem_iUnion.1 hj
  exact mem_iUnion.2 ⟨⟨j, Finset.mem_range.1 hjb⟩, by rwa [addressInterval_child]⟩

private theorem addressInterval_child_disjoint (n : ℕ) (i : ι n) {j k : Fin b} (hjk : j < k) :
    Disjoint (addressInterval children mass (n + 1) (children n (i, j)))
      (addressInterval children mass (n + 1) (children n (i, k))) := by
  rw [addressInterval_child, addressInterval_child, Set.disjoint_left]
  intro x hxj hxk
  exact hxj.2.not_ge (hxk.1.trans' (add_le_add_right (prefixMass_mono _ hjk) _))

variable [Unique (ι 0)]

include consistent in
private theorem existsUnique_addressIndex (n : ℕ) (t : Ico (0 : ℝ) (mass 0 default : ℝ)) :
    ∃! i : ι n, (t : ℝ) ∈ addressInterval children mass n i := by
  induction n with
  | zero =>
    exact ⟨default, by simp [addressInterval, leftEndpoint, t.property],
      fun i _ => Unique.uniq inferInstance i⟩
  | succ n ih =>
    obtain ⟨i, hi, huniq⟩ := ih
    obtain ⟨j, hj⟩ := mem_iUnion.1 (addressInterval_child_cover consistent n i hi)
    refine ⟨children n (i, j), hj, ?_⟩
    intro k hk
    obtain ⟨⟨p, q⟩, rfl⟩ := (children n).surjective k
    have hp := huniq p (addressInterval_child_subset consistent n p q hk)
    subst p
    rcases lt_trichotomy q j with h | h | h
    · exact (Set.disjoint_left.1 (addressInterval_child_disjoint n i h) hk hj).elim
    · rw [h]
    · exact (Set.disjoint_left.1 (addressInterval_child_disjoint n i h) hj hk).elim

/-- The node at depth `n` of the address sampled by `t`. -/
noncomputable def addressIndex (n : ℕ) (t : Ico (0 : ℝ) (mass 0 default : ℝ)) : ι n :=
  (existsUnique_addressIndex consistent n t).exists.choose

private theorem addressIndex_mem (n : ℕ) (t : Ico (0 : ℝ) (mass 0 default : ℝ)) :
    (t : ℝ) ∈ addressInterval children mass n (addressIndex consistent n t) :=
  (existsUnique_addressIndex consistent n t).exists.choose_spec

theorem addressIndex_eq_iff (n : ℕ) (t : Ico (0 : ℝ) (mass 0 default : ℝ)) (i : ι n) :
    addressIndex consistent n t = i ↔ (t : ℝ) ∈ addressInterval children mass n i := by
  refine ⟨fun h => h ▸ addressIndex_mem consistent n t, fun h => ?_⟩
  obtain ⟨k, _, hk⟩ := existsUnique_addressIndex consistent n t
  exact (hk _ (addressIndex_mem consistent n t)).trans (hk _ h).symm

theorem addressIndex_parent (n : ℕ) (t : Ico (0 : ℝ) (mass 0 default : ℝ)) :
    ((children n).symm (addressIndex consistent (n + 1) t)).1 = addressIndex consistent n t := by
  obtain ⟨⟨i, j⟩, hij⟩ := (children n).surjective (addressIndex consistent (n + 1) t)
  rw [← hij, Equiv.symm_apply_apply]
  apply ((addressIndex_eq_iff consistent n t i).2 ?_).symm
  apply addressInterval_child_subset consistent n i j
  rw [hij]
  exact addressIndex_mem consistent (n + 1) t

/-- The interval of root mass equipped with Lebesgue measure. -/
noncomputable def addressVolume (m : ℝ≥0) : Measure (Ico (0 : ℝ) (m : ℝ)) :=
  volume.comap Subtype.val

private theorem measurableEmbedding_addressVal (m : ℝ≥0) :
    MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) (m : ℝ) → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ico

theorem addressVolume_univ (m : ℝ≥0) : addressVolume m univ = (m : ℝ≥0∞) := by
  rw [addressVolume, Measure.comap_apply _ Subtype.val_injective
    (measurableEmbedding_addressVal m).measurableSet_image',
    image_univ, Subtype.range_coe, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]
  exact MeasurableSet.univ

include consistent in
private theorem addressInterval_subset_root (n : ℕ) (i : ι n) :
    addressInterval children mass n i ⊆ Ico (0 : ℝ) (mass 0 default : ℝ) := by
  induction n with
  | zero => rw [Unique.uniq inferInstance i, addressInterval, leftEndpoint, zero_add]
  | succ n ih =>
    obtain ⟨⟨p, j⟩, rfl⟩ := (children n).surjective i
    exact (addressInterval_child_subset consistent n p j).trans (ih p)

theorem addressFiber_measurable (n : ℕ) (i : ι n) :
    MeasurableSet {t | addressIndex consistent n t = i} := by
  simp_rw [addressIndex_eq_iff]
  exact measurableSet_Ico.preimage measurable_subtype_coe

theorem addressVolume_fiber (n : ℕ) (i : ι n) :
    addressVolume (mass 0 default) {t | addressIndex consistent n t = i} = (mass n i : ℝ≥0∞) := by
  rw [addressVolume, Measure.comap_apply _ Subtype.val_injective
    (measurableEmbedding_addressVal (mass 0 default)).measurableSet_image' _
    (addressFiber_measurable consistent n i)]
  have himage : Subtype.val '' {t | addressIndex consistent n t = i} =
      addressInterval children mass n i := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (addressIndex_eq_iff consistent n t i).1 ht
    · intro hx
      exact ⟨⟨x, addressInterval_subset_root consistent n i hx⟩,
        (addressIndex_eq_iff consistent n _ i).2 hx, rfl⟩
  rw [himage, addressInterval, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]

/-- Summable bad-node masses exclude infinitely many bad nodes on almost every address. -/
theorem ae_addressIndex_eventually_good (bad : ∀ n, Finset (ι n))
    (hbad : (∑' n, ∑ i ∈ bad n, (mass n i : ℝ≥0∞)) ≠ ⊤) :
    ∀ᵐ t ∂addressVolume (mass 0 default), ∀ᶠ n in atTop, addressIndex consistent n t ∉ bad n := by
  classical
  let B (n : ℕ) := {t | addressIndex consistent n t ∈ bad n}
  apply ae_eventually_notMem (s := B)
  refine ne_top_of_le_ne_top hbad (ENNReal.tsum_le_tsum fun n => ?_)
  have hB : B n = ⋃ i ∈ bad n, {t | addressIndex consistent n t = i} := by
    ext t
    simp [B]
  rw [hB]
  exact (measure_biUnion_finset_le _ _).trans_eq (Finset.sum_congr rfl fun i _ =>
    addressVolume_fiber consistent n i)

end MatrixChaos.Spectra.Addresses
