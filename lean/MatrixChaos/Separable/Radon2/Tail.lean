module

public import MatrixChaos.Separable.Radon2.Positive
import MatrixChaos.Separable.Radon2.Tests
import MatrixChaos.Separable.Radon2.Multiplier
import MatrixChaos.Separable.Radon1.Aligned
import MatrixChaos.Separable.Radon1.Limit
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.exists_smooth_version_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.Order.LiminfLimsup

/-! # The zero–one law for infinite local variation

After discarding the noise up to any time, the smooth density ratio yields the
same event of infinite variation. Countable tests identify that event in the
augmented future σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Set Matrix
open scoped NNReal ENNReal Topology

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private abbrev RadonSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev RadonMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev RadonTest (d : ℕ) := TestFunction (⊤ : Opens (RadonSpace d)) ℝ ⊤
private abbrev RadonDist (d : ℕ) := Distribution (⊤ : Opens (RadonSpace d)) (RadonMat d) ⊤

omit [IsProbabilityMeasure P] in
private theorem radon_measurableSet_augmented {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A B : Set Ω} (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[m] B) (h : A =ᵐ[P] B) :
    MeasurableSet[m ⊔ MeasurableSpace.generateFrom {s | MeasurableSet[mΩ] s ∧ P s = 0}] A := by
  let f (s : Set Ω) : Ω → ℝ := s.indicator fun _ => 1
  have hf : Measurable[mΩ] (f A) := measurable_const.indicator hA
  have hg : Measurable[m] (f B) := measurable_const.indicator hB
  have he : f A =ᵐ[P] f B := h.mono fun ω hω => by
    change (ω ∈ A) = (ω ∈ B) at hω
    simp only [f, indicator]
    congr 1
  have hfm := measurable_sup_nullSets_of_ae_eq hm hf hg he
  have hmA := measurableSet_support hfm
  have hsupport : Function.support (f A) = A := by
    ext ω
    simp [f, Function.mem_support]
  rwa [hsupport] at hmA

omit mΩ [IsProbabilityMeasure P] in
private theorem radon_measurable_pairing_of_sections {m : MeasurableSpace Ω}
    {F : Ω → RadonSpace d → RadonMat d}
    (hc : ∀ ω, Continuous (F ω)) (hm : ∀ x, Measurable[m] (fun ω => F ω x))
    (Ψ : Fin d → Fin d → RadonTest d) :
    Measurable[m] (fun ω => funPairing (testMatrix Ψ) (F ω)) := by
  let _ : MeasurableSpace Ω := m
  let _ : PseudoMetrizableSpace (RadonMat d) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact RandDist.measurable_funPairing
    ((measurable_uncurry_of_continuous_of_measurable (u := fun x ω => F ω x) hc hm).comp
      measurable_swap) Ψ

omit mΩ [IsProbabilityMeasure P] in
private theorem radon_measurable_limsup_sup {m : MeasurableSpace Ω} {ι : Type*} [Countable ι]
    {F : ι → ℕ → Ω → ℝ} (hF : ∀ i n, Measurable[m] (F i n)) :
    Measurable[m] (fun ω => ⨆ i, limsup (fun n => ‖F i n ω‖ₑ) atTop) := by
  simp only [limsup_eq_iInf_iSup_of_nat']
  exact Measurable.iSup fun i => Measurable.iInf fun k => Measurable.iSup fun n => (hF i _).enorm

private theorem radon_measurable_ratio (hd : 2 ≤ d) (hk : SatisfiesK1 k₀) (h₀ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (s t : ℝ≥0) (hst : s ≤ t) (x : RadonSpace d) :
    let G := ⨆ u : ℝ≥0, ⨆ y : RadonSpace d,
      MeasurableSpace.comap (fun ω => X (s + u) ω y - X s ω y) inferInstance
    Measurable[G ⊔ MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0}]
      (fun ω => E t ω x * (E s ω x)⁻¹) := by
  intro G
  let N := MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0}
  let _ : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := iSup_le fun u => iSup_le fun y =>
    (Measurable.of_eval_matrix _ fun i j =>
      ((hX.measurable (s + u) y).eval_matrix (i := i) (j := j)).sub
        ((hX.measurable s y).eval_matrix (i := i) (j := j))).comap_le
  have hN : N ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1
  have hfield := measurable_sepChaos_band hX hk h₀ β hst (id : RadonSpace d → RadonSpace d)
  have hband : sepBandNoise X s t (id : RadonSpace d → RadonSpace d) ≤ G := by
    refine iSup_le fun u => ?_
    rw [MeasurableSpace.comap_process_pi]
    refine iSup_le fun y => ?_
    have he : s + ((u : ℝ≥0) - s) = u := add_tsub_cancel_of_le u.2.1
    rw [← he]
    exact le_iSup_of_le ((u : ℝ≥0) - s) (le_iSup
      (fun y => MeasurableSpace.comap (fun ω => X (s + ((u : ℝ≥0) - s)) ω y - X s ω y)
        inferInstance) y)
  have hW : Measurable[G ⊔ N]
      (sepChaos (isSepNoise_restart hX s hk.1) β (t - s) (Real.exp (s : ℝ) • x)) :=
    (measurable_pi_apply x).comp (hfield.mono (sup_le_sup_right hband _) le_rfl)
  have hInv : Measurable (fun B : RadonMat d => B⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hm (r : ℝ≥0) : Measurable[mΩ] (fun ω => E r ω x) :=
    (hE.1 r).comp (measurable_id.prodMk measurable_const)
  have hratio : Measurable[mΩ] (fun ω => E t ω x * (E s ω x)⁻¹) :=
    Measurable.of_eval_matrix _ fun i j => by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ =>
        ((hm t).eval_matrix (i := i) (j := k)).mul
          ((hInv.comp (hm s)).eval_matrix (i := k) (j := j))
  have he := measurable_sup_nullSets_of_ae_eq (sup_le hG hN) hratio hW
    (sepChaos_band_eq_mul_inv_ae hd hX hk h₀ β hE hst x)
  change Measurable[(G ⊔ N) ⊔ N] _ at he
  rwa [sup_assoc, sup_idem] at he

private theorem radon_variation_mem_future (hd : 2 ≤ d) (hk : SatisfiesK1 k₀) (h₀ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hs : ∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => E t ω x i j))
    (hdet : ∀ t ω x, (E t ω x).det ≠ 0) {M : Ω → RadonDist d}
    (hM : IsSepChaosLimit hX β M) (K : Compacts (RadonSpace d)) (s : ℝ≥0)
    (hA : MeasurableSet {ω | radonVariation (K : Set (RadonSpace d)) (M ω) = ⊤}) :
    let G := ⨆ u : ℝ≥0, ⨆ y : RadonSpace d,
      MeasurableSpace.comap (fun ω => X (s + u) ω y - X s ω y) inferInstance
    MeasurableSet[G ⊔ MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0}]
      {ω | radonVariation (K : Set (RadonSpace d)) (M ω) = ⊤} := by
  intro G
  let N := MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0}
  let _ : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := iSup_le fun u => iSup_le fun y =>
    (Measurable.of_eval_matrix _ fun i j =>
      ((hX.measurable (s + u) y).eval_matrix (i := i) (j := j)).sub
        ((hX.measurable s y).eval_matrix (i := i) (j := j))).comap_le
  have hGN : G ⊔ N ≤ mΩ :=
    sup_le hG (MeasurableSpace.generateFrom_le fun _ h => h.1)
  obtain ⟨B, hB, hBsup⟩ := exists_countable_radonUnitTests K
  let := hB.to_subtype
  obtain ⟨j, hj⟩ := RandDist.subset_supportBall K.isCompact
  obtain ⟨a, ha, hlim⟩ := exists_tendsto_funPairing_radon hE
    (fun t ω i j => (hs t ω i j).continuous) hM j (lt_add_one (β ^ 2 * tensorC σS2 σΩ2 / 2))
  let C (ω : Ω) (x : RadonSpace d) := (E s ω x)⁻¹
  have hCs (ω : Ω) := contDiff_radon_matrix_inv (hs s ω) (hdet s ω)
  let W (n : ℕ) (ω : Ω) (x : RadonSpace d) := E (max s (a n)) ω x * C ω x
  have hc (t : ℝ≥0) (ω : Ω) : Continuous (E t ω) :=
    continuous_pi fun i => continuous_pi fun l => (hs t ω i l).continuous
  have hWc (n : ℕ) (ω : Ω) : Continuous (W n ω) :=
    (hc _ ω).mul (continuous_pi fun i => continuous_pi fun l => (hCs ω i l).continuous)
  let F (i : B) (n : ℕ) (ω : Ω) := funPairing (testMatrix i.val.val) (W n ω)
  have hF (i : B) (n : ℕ) : Measurable[G ⊔ N] (F i n) :=
    radon_measurable_pairing_of_sections (hWc n)
      (fun x => radon_measurable_ratio hd hk h₀ hE s _ (le_max_left _ _) x) i.val.val
  let S := {ω | (⨆ i : B, limsup (fun n => ‖F i n ω‖ₑ) atTop) = (⊤ : ℝ≥0∞)}
  have hS : MeasurableSet[G ⊔ N] S :=
    measurableSet_eq_fun (radon_measurable_limsup_sup hF) measurable_const
  have hEq : {ω | radonVariation (K : Set (RadonSpace d)) (M ω) = ⊤} =ᵐ[P] S := by
    filter_upwards [hlim] with ω hω
    let L (Ψ : Fin d → Fin d → RadonTest d) :=
      matPairing (radonRightTest (C ω) (hCs ω) Ψ) (M ω)
    have hLc : Continuous L :=
      (RandDist.continuous_matPairing _).comp (continuous_radonRightTest _ _)
    have hdetC (x : RadonSpace d) : (C ω x).det ≠ 0 := by
      change ((E s ω x)⁻¹).det ≠ 0
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero (hdet s ω x)
    have hlimsup (i : B) : limsup (fun n => ‖F i n ω‖ₑ) atTop = ‖L i.val.val‖ₑ := by
      let Φ := radonRightTest (C ω) (hCs ω) i.val.val
      have hΦ : ∀ i l, tsupport (Φ i l) ⊆ RandDist.supportBall d j :=
        fun k l => (tsupport_radonRightTest_subset K.isCompact.isClosed (hCs ω)
          i.val.prop.1 k l).trans hj
      have ht : Tendsto (fun n => F i n ω) atTop (𝓝 (L i.val.val)) := by
        apply (hω Φ hΦ).congr'
        filter_upwards [ha.eventually (eventually_ge_atTop s)] with n hn
        simpa only [F, W, max_eq_right hn] using funPairing_radonRightTest (C ω)
          (E (a n) ω) (hCs ω) i.val.val
      exact ht.enorm.limsup_eq
    change (radonVariation (K : Set (RadonSpace d)) (M ω) = ⊤) =
      ((⨆ i : B, limsup (fun n => ‖F i n ω‖ₑ) atTop) = ⊤)
    simp_rw [hlimsup]
    rw [← hBsup L hLc]
    exact propext (radonVariation_eq_top_iff_rightTest K.isCompact (hCs ω) hdetC (M ω))
  have hm := radon_measurableSet_augmented hGN hA hS hEq
  change MeasurableSet[(G ⊔ N) ⊔ N] _ at hm
  rwa [sup_assoc, sup_idem] at hm

/-- On each closed ball of positive radius, the limit has infinite variation almost surely. -/
theorem ae_radonVariation_closedBall_eq_top
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, radonVariation (Metric.closedBall x r) (M ω) = ⊤ := by
  obtain ⟨E, hE, hs, hdet, _⟩ := exists_smooth_version_sepChaos hd hS hΩ hne hk hX β
  have h₀ := hk.apply_zero hd
  let K : Compacts (RadonSpace d) := ⟨Metric.closedBall x r, isCompact_closedBall _ _⟩
  let A := {ω | radonVariation (K : Set (RadonSpace d)) (M ω) = ⊤}
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  let mInf := ⨆ t, ℱ t
  have hmInf : mInf ≤ mΩ := iSup_le ℱ.le
  let N := MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0}
  let _ : MeasurableSpace Ω := mΩ
  have hN : N ≤ mInf := le_sup_right.trans (le_iSup ℱ 0)
  obtain ⟨B, hB, hBsup⟩ := exists_countable_radonUnitTests K
  let := hB.to_subtype
  have hA : MeasurableSet[mΩ] A := by
    have he (ω : Ω) := hBsup (fun Ψ => matPairing Ψ (M ω)) (RandDist.continuous_matPairing _)
    change MeasurableSet[mΩ] {ω | (⨆ i : radonUnitTests (K : Set (RadonSpace d)),
      ‖matPairing i.val (M ω)‖ₑ) = (⊤ : ℝ≥0∞)}
    simp_rw [he]
    exact measurableSet_eq_fun (Measurable.iSup fun i : B => (hM.1 i.val.val).enorm)
      measurable_const
  obtain ⟨j, hj⟩ := RandDist.subset_supportBall K.isCompact
  obtain ⟨a, _, hlim⟩ := exists_tendsto_funPairing_radon hE
    (fun t ω i j => (hs t ω i j).continuous) hM j (lt_add_one (β ^ 2 * tensorC σS2 σΩ2 / 2))
  let F (i : B) (n : ℕ) (ω : Ω) := funPairing (testMatrix i.val.val) (E (a n) ω)
  have hF (i : B) (n : ℕ) : Measurable[mInf] (F i n) := by
    let : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    apply radon_measurable_pairing_of_sections
      (fun ω => continuous_pi fun i => continuous_pi fun l => (hs (a n) ω i l).continuous)
    intro y
    exact ((stronglyMeasurable_sepChaos_filtration hX h₀ β hE (a n) y).measurable).mono
      (le_iSup ℱ (a n)) le_rfl
  let S := {ω | (⨆ i : B, limsup (fun n => ‖F i n ω‖ₑ) atTop) = (⊤ : ℝ≥0∞)}
  have hS' : MeasurableSet[mInf] S :=
    measurableSet_eq_fun (radon_measurable_limsup_sup hF) measurable_const
  have hEq : A =ᵐ[P] S := by
    filter_upwards [hlim] with ω hω
    have hl (i : B) : limsup (fun n => ‖F i n ω‖ₑ) atTop = ‖matPairing i.val.val (M ω)‖ₑ :=
      (hω i.val.val fun k l => (i.val.prop.1 k l).trans hj).enorm.limsup_eq
    change (radonVariation (K : Set (RadonSpace d)) (M ω) = ⊤) =
      ((⨆ i : B, limsup (fun n => ‖F i n ω‖ₑ) atTop) = ⊤)
    simp_rw [hl]
    unfold radonVariation
    rw [hBsup (fun Ψ => matPairing Ψ (M ω)) (RandDist.continuous_matPairing _)]
  have hAInf : MeasurableSet[mInf] A := by
    have he := radon_measurableSet_augmented hmInf hA hS' hEq
    change MeasurableSet[mInf ⊔ N] A at he
    rwa [sup_eq_left.mpr hN] at he
  have hInd : Indep mInf (MeasurableSpace.generateFrom {A}) P := by
    apply indep_iSup_of_directed_le _ ℱ.le (MeasurableSpace.generateFrom_singleton_le hA)
      (Monotone.directed_le (fun _ _ h => ℱ.mono h))
    intro s
    exact indep_of_indep_of_le_right (MatrixChaos.Indep.sup_nullSets (indep_restart hX s).symm)
      (MeasurableSpace.generateFrom_singleton_le
        (radon_variation_mem_future hd (hk.satisfiesK1 hd) h₀ hE hs hdet hM K s hA))
  have hSelf := hInd.indepSet_of_measurableSet hAInf (MeasurableSpace.measurableSet_generateFrom
    (mem_singleton A))
  have hpos := measure_radonVariation_closedBall_eq_top_pos hd hS hΩ hne hk hX hβ hα hM x hr
  exact (mem_ae_iff_prob_eq_one hA).2
    ((measure_eq_zero_or_one_of_indepSet_self hSelf).resolve_left hpos.ne')

/-- Countably many compact balls suffice to test every nonempty open set at once. -/
theorem ae_radonVariation_all_open (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) :
    ∀ᵐ ω ∂P, ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      ∃ K, K ⊆ U ∧ IsCompact K ∧
        radonVariation K (M ω) = ⊤ := by
  let q := denseSeq (EuclideanSpace ℝ (Fin d))
  have hall (n k : ℕ) : ∀ᵐ ω ∂P,
      radonVariation (Metric.closedBall (q n) (1 / (k + 1 : ℝ))) (M ω) = ⊤ :=
    ae_radonVariation_closedBall_eq_top hd hS hΩ hne hk₀ hX hβ hα hM (q n) (by positivity)
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun k => hall n k] with ω hω U hU hUn
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).exists_dist_lt
    x (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hdist : dist (q n) x < ε / 2 := by simpa only [q, dist_comm] using hn
  exact ⟨_, (Metric.closedBall_subset_ball' (by linarith only [hk, hdist])).trans hεU,
    isCompact_closedBall _ _, hω n k⟩

end MatrixChaos.Separable
