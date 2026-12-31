module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import ScalarMultifractal.One.Blocks.Tests
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Shells.Tails
import QuenchedIntermittency.Lower.Bad.Counting
import ScalarMultifractal.ExceptionalLeaves.UpperShells
import ScalarMultifractal.One.Blocks.Pattern
import ScalarMultifractal.One.Blocks.Shells

/-! # The count of test (ii) (Section 14.1, Step 2c)

Source: `sections/14b-one.tex:76`. The shells `(r_j - s₀, r_j + 2]` of different blocks are disjoint,
and the shells above `r_j + 2` are counted by the Gaussian bound for nested cells. The amplitude
`σ̄_w⁻¹ 3^{γw} ≤ C √γ` makes each probability small. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Dimension.Local
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

/-- Events of disjoint groups of independent `σ`-algebras are independent. -/
private theorem iIndepSet_of_disjoint {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : κ → MeasurableSpace Ω} (hm : ∀ k, m k ≤ mΩ) (hind : iIndep m μ)
    {T : ι → Set κ} (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet[⨆ k ∈ T i, m k] (E i)) : iIndepSet E μ := by
  classical
  have hE' (i : ι) : MeasurableSet (E i) := iSup₂_le (fun k _ ↦ hm k) _ (hE i)
  refine (iIndepSet_iff_meas_biInter hE').2 fun s ↦ ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
    refine (Indep_iff _ _ _).1 (indep_iSup_of_disjoint hm hind (S := T i) (T := ⋃ j ∈ s, T j)
      (Set.disjoint_iUnion₂_right.2 fun j hj ↦ hT i j fun h ↦ hi (h ▸ hj))) _ _ (hE i) ?_
    exact @Finset.measurableSet_biInter _ _ (⨆ k ∈ ⋃ j ∈ s, T j, m k) _ s fun j hj ↦
      (biSup_mono (f := m) fun k hk ↦ Set.mem_biUnion hj hk) _ (hE j)

variable {d : ℕ} [NeZero d]

/-- The window of index `i`, with its centre in `3^{w-2} ℤ^d`. -/
private noncomputable def shellWindow (s₀ : ℕ) (r : ℤ) (v : Fin d → ℤ) (ρ : Vec d) (i : ℕ) :
    Root.Window d where
  rot := 1
  centre := windowCentre s₀ r (latticePt r v) ρ i
  scale := r - s₀
  centre_mem := by
    have h3 : (3 : ℝ) ≠ 0 := three_ne_zero
    have hr : (3 : ℝ) ^ r = 3 ^ (r - s₀ - 2) * (3 ^ (s₀ + 1) * 3) := by
      rw [← pow_succ, ← zpow_natCast, ← zpow_add₀ h3]
      congr 1
      push_cast
      ring
    refine ⟨((3 : ℤ) ^ (s₀ + 1) * 3) • v + Pi.single 0 ((if 0 < ((3 : ℝ) ^ (-r) • (ρ - latticePt r v)) 0 then
      -(3 : ℤ) ^ (s₀ + 1) else (3 : ℤ) ^ (s₀ + 1)) + i * (⌈4 * Real.sqrt d⌉₊ * 9)), funext fun a ↦ ?_⟩
    have hs : (3 : ℝ) ^ (s₀ + 1) * 3 * 3 ^ (-(s₀ : ℤ)) = 9 := by
      rw [zpow_neg, zpow_natCast, pow_succ]; field_simp; norm_num
    simp only [windowCentre, windowShift, latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    by_cases ha : a = 0
    · subst ha
      simp only [Pi.single_eq_same]
      split_ifs <;> push_cast <;> linear_combination
        (3 : ℝ) ^ (r - s₀ - 2) * (i * ⌈4 * Real.sqrt d⌉₊) * hs
    · simp only [Pi.single_eq_of_ne ha]
      push_cast
      ring

open Classical in
/-- **The count of test (ii).** -/
theorem exists_shellTest_failures (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (J s₀ : ℕ)
    (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (η : ℝ) (hη : 0 < η) (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (k : ℕ) (r : Fin k → ℤ) (v : Fin k → Fin d → ℤ) (ρ : Fin k → Vec d) (x : Vec d),
      (∀ j, r j ≤ -2) → (∀ j j', j < j' → r j' + 2 ≤ r j - s₀) →
      (∀ j, x ∈ closure (cube (latticePt (r j) (v j)) (r j))) → ∀ n : ℕ,
      M.P.toMeasure {ω | 2 * n ≤ (Finset.univ.filter fun j ↦
          ¬ ShellTest M η J s₀ (r j) (latticePt (r j) (v j)) (ρ j) ω).card + 1} ≤
        2 * (2 ^ k * ENNReal.ofReal δ ^ n) := by
  obtain ⟨c₁, hc₁, -, H₁⟩ := windowShellSum_gaussian d
  obtain ⟨c₂, hc₂, H₂⟩ := ExceptionalLeaves.exists_upperShell_gaussian d
  obtain ⟨_, γ₁, -, hγ₁, H₃⟩ := Root.sigmaBar_root_bounds d hcstar
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hlim {c a : ℝ} (hc : 0 < c) :
      Filter.Tendsto (fun t : ℝ ↦ a * Real.exp (-(c * t ^ 2))) Filter.atTop (nhds 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop hc))).const_mul a
  obtain ⟨t, ht1, ht2, ht⟩ := (((hlim (a := J * 2) hc₁).eventually_le_const hδ).and
    (((hlim (a := 1) (div_pos hc₂ (pow_pos hd0 3))).eventually_le_const hδ).and
      (Filter.eventually_gt_atTop 0))).exists
  refine ⟨min γ₁ (min (1 / (s₀ + 2)) ((Real.sqrt cstar * η / (8 * t)) ^ 2)),
    lt_min hγ₁ (lt_min (by positivity) (by positivity)), fun γ M hM hγ k r v ρ x hr hsep hx n ↦ ?_⟩
  obtain rfl : M.gamma = γ := hM.1
  have hγ0 := M.shellPrefix.gamma_pos
  let V (j : Fin k) (i : ℕ) := shellWindow s₀ (r j) (v j) (ρ j) i
  have hinj : Function.Injective r := StrictAnti.injective fun j j' h ↦ by
    have := hsep j j' h
    lia
  -- failure of the test needs a large lower or upper sum
  have hfail (ω : ℤ → ShellField d) (j : Fin k)
      (h : ¬ ShellTest M η J s₀ (r j) (latticePt (r j) (v j)) (ρ j) ω) :
      (∃ i < J, t < windowShellSum M.gamma (r j + 2) (V j i) ω) ∨
        t < upperShellSize M.gamma (latticePt (r j) (v j)) (r j) ω := by
    by_contra! hc
    refine h fun i hi ↦ (skewSize_window_le M (γ := M.gamma) (q := latticePt (r j) (v j)) (r := r j)
      (by linarith only [hr j]) (V j i) rfl (by change r j - s₀ ≤ r j + 2; lia) ?_ ω).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · exact (subset_closure.trans (closure_window_subset hs (r j) _ (ρ j) hi)).trans
        (TwoLevel.chainA_cube_subset _ (by lia))
    · have hA := (H₃ M hM.2.1 (hγ.trans (min_le_left _ _)) (r j - s₀) (r j - s₀) le_rfl).1
      have h3 : (3 : ℝ) ^ (M.gamma * ((r j + 2 : ℤ) - (V j i).scale)) ≤ 3 := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
        have h1 := (le_div_iff₀ (by positivity)).1 (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))
        change M.gamma * (((r j + 2 : ℤ) : ℝ) - ((r j - s₀ : ℤ) : ℝ)) ≤ 1
        push_cast
        linarith only [h1]
      have hsq : Real.sqrt M.gamma ≤ Real.sqrt cstar * η / (8 * t) :=
        Real.sqrt_le_iff.2 ⟨by positivity, hγ.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
      have hsum : windowShellSum M.gamma (r j + 2) (V j i) ω +
          (3 : ℝ) ^ (M.gamma * ((r j + 2 : ℤ) - (V j i).scale)) *
            upperShellSize M.gamma (latticePt (r j) (v j)) (r j) ω ≤ 4 * t := by
        have h1 := hc.1 i hi
        have h2 := (mul_le_mul_of_nonneg_left hc.2 (by positivity)).trans
          (mul_le_mul_of_nonneg_right h3 ht.le)
        linarith only [h1, h2]
      have hc0 : 0 < Real.sqrt cstar := Real.sqrt_pos.2 hcstar
      calc _ ≤ 2 * (Real.sqrt cstar)⁻¹ * (Real.sqrt cstar * η / (8 * t)) * (4 * t) :=
            (mul_le_mul_of_nonneg_left hsum (mul_nonneg (inv_nonneg.2 (Annealed.sigmaBar M _).2.le)
              (by positivity))).trans (mul_le_mul_of_nonneg_right
              (hA.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) (by positivity))
        _ = η := by field_simp; ring
  let E (j : Fin k) : Set (ℤ → ShellField d) :=
    {ω | ∃ i < J, t < windowShellSum M.gamma (r j + 2) (V j i) ω}
  -- the lower sums are independent
  have hlow : M.P.toMeasure {ω | n ≤ (Finset.univ.filter fun j ↦ ω ∈ E j).card} ≤
      2 ^ k * ENNReal.ofReal δ ^ n := by
    have hEm (j : Fin k) : MeasurableSet[⨆ l ∈ Set.Ioc (r j - s₀) (r j + 2),
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l) inferInstance] (E j) := by
      have he : E j = ⋃ i ∈ Set.Iio J, {ω | t < windowShellSum M.gamma (r j + 2) (V j i) ω} := by
        ext ω; simp [E]
      rw [he]
      refine @MeasurableSet.biUnion _ _ (_) _ _ (Set.to_countable _) fun i _ ↦ ?_
      refine @measurable_windowShellSum d _ (_) M.gamma (r j + 2) (V j i) id (fun l hl ↦ ?_) _
        measurableSet_Ioi
      exact (measurable_windowShellSize M.gamma l (V j i)).comp (Measurable.of_comap_le
        (le_iSup₂ (f := fun l (_ : l ∈ Set.Ioc (r j - s₀) (r j + 2)) ↦
          MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l) inferInstance) l
          (Finset.mem_Ioc.1 hl)))
    have hcoord (l : ℤ) : MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l) inferInstance ≤
        MeasurableSpace.pi := (measurable_pi_apply l).comap_le
    refine (measure_mono fun ω hω ↦ ?_).trans ((QuenchedIntermittency.qilowB_failure_count (fun j ↦ iSup₂_le (fun l _ ↦ hcoord l) _ (hEm j))
      (iIndepSet_of_disjoint hcoord M.shellPrefix.independent.iIndep (fun j j' hne ↦ ?_) hEm)
      (fun j ↦ ?_) n).trans_eq (by rw [Fintype.card_fin]))
    · rw [Set.mem_ofPred_eq] at hω ⊢
      convert hω
    · refine Set.disjoint_left.2 fun l hl hl' ↦ ?_
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsep j j' h; have := hl.1; have := hl'.2; lia
      · have := hsep j' j h; have := hl'.1; have := hl.2; lia
    · have he : E j ⊆ ⋃ i : Fin J, {ω | t < windowShellSum M.gamma (r j + 2) (V j i) ω} :=
        fun ω ⟨i, hi, h⟩ ↦ Set.mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
      refine (measure_mono he).trans ((measure_iUnion_fintype_le _ _).trans
        ((Finset.sum_le_sum fun (i : Fin J) _ ↦ ((H₁ M (V j i)).2 (r j + 2)).2 t ht.le).trans ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul,
        ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal ht1
  -- the upper sums belong to nested cells
  have hupp : M.P.toMeasure {ω | n ≤ (Finset.univ.filter fun j ↦
      t < upperShellSize M.gamma (latticePt (r j) (v j)) (r j) ω).card} ≤
        2 ^ k * ENNReal.ofReal δ ^ n := by
    have h := (H₂ M.gamma cstar M hM (Finset.univ.image r) (by simpa using hr)
      (Function.extend r v 0) x (by simpa [hinj.extend_apply] using hx)).2 n t ht.le
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
    refine le_trans (measure_mono fun ω hω ↦ ?_) (h.trans (mul_le_mul_right ?_ _))
    · rw [Set.mem_ofPred_eq, Finset.filter_image, Finset.card_image_of_injective _ hinj]
      simp only [hinj.extend_apply]
      rw [Set.mem_ofPred_eq] at hω
      convert hω
    · rw [← ENNReal.ofReal_pow hδ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_mul] at ht2
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_nonneg _) ht2 n)
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hlow hupp).trans_eq (two_mul _).symm))
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
  have h1 := (Finset.card_le_card (s := Finset.univ.filter fun j ↦
    ¬ ShellTest M η J s₀ (r j) (latticePt (r j) (v j)) (ρ j) ω) (t := (Finset.univ.filter fun j ↦ ω ∈ E j) ∪
      Finset.univ.filter fun j ↦ t < upperShellSize M.gamma (latticePt (r j) (v j)) (r j) ω)
    fun j hj ↦ by
      rw [← Finset.filter_or, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hfail ω j (Finset.mem_filter.1 hj).2⟩).trans (Finset.card_union_le _ _)
  lia

end ScalarMultifractal.One.Blocks
