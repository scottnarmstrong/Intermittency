module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Blocks.Tests
import AnomalousScaling.Exports.ShellPolish
import AnomalousScaling.Ext.Readout.Locality
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Frozen.cubeError_moment_le
import ScalarMultifractal.One.Blocks.Failures
import ScalarMultifractal.One.Blocks.Fresh
import ScalarMultifractal.One.Blocks.Independence

/-! # The test (i) of a block and its count (Section 14.1, Steps 2a--2c)

Source: `sections/14b-one.tex:52-54, 68, 84`. The compact set `𝒵_S` contains `M^S` outside an event of
probability `δ/(4J)`; test (i) fails with probability at most `δ`, independently over the blocks. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ} [NeZero d]

/-- `ℙ[e(W; w) > η] ≤ δ` for `γ` small. -/
private theorem exists_error_prob_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (x : Vec d) (w : ℤ),
      M.P.toMeasure {ω | ¬ cubeError M w x w (1 / 32) ω ≤ η} ≤ ENNReal.ofReal δ := by
  obtain ⟨C, c, γ₀, hC, hc, hγ₀, H⟩ := cubeError_moment_le d hd cstar hcstar (3 / 4) (by norm_num)
  refine ⟨min (min γ₀ c) ((δ * η / C) ^ 2), by positivity, fun γ hγ hle M hM hrot x w ↦ ?_⟩
  simp only [le_min_iff] at hle
  have h := H γ hγ hle.1.1 M hM hrot w x w le_rfl 1 le_rfl ((one_le_div hγ).2 hle.1.2)
  have hm : Measurable (cubeError M w x w (1 / 32)) :=
    Root.measurable_rootAdjustedError M.nu_pos (one_mem _) x w w (by norm_num) (Annealed.sigmaBar M w).2
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, one_mul] at h
  have hC0 : 0 < C := one_pos.trans_le hC
  have hs : C * Real.sqrt γ ≤ δ * η := by
    have := Real.sqrt_le_sqrt hle.2
    rw [Real.sqrt_sq (by positivity), le_div_iff₀ hC0] at this
    linarith only [this]
  have hη' : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  refine (measure_mono fun ω hω ↦ ?_).trans ((meas_ge_le_lintegral_div hm.enorm.aemeasurable hη'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_of_le_mul (h.trans ?_)))
  · change ENNReal.ofReal η ≤ ‖cubeError M w x w (1 / 32) ω‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((not_le.1 hω).le.trans (le_abs_self _))
  · rw [← ENNReal.ofReal_mul hδ.le]
    exact ENNReal.ofReal_le_ofReal hs

omit [NeZero d] in
private theorem measurableSet_average {Ω : Type*} [MeasurableSpace Ω] {J : ℕ}
    {X : Fin J → Ω → Mat d} (hX : ∀ i, Measurable (X i)) (β : ℝ) :
    MeasurableSet {ω | ∀ ξ : Vec d, β * vecNormSq ξ ≤
      vecDot ξ (matVecMul ((J : ℝ)⁻¹ • ∑ i, X i ω) ξ)} := by
  have hcl : IsClosed {A : Fin d → Fin d → ℝ | ∀ ξ : Vec d, β * vecNormSq ξ ≤
      vecDot ξ (matVecMul (A : Mat d) ξ)} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun ξ ↦ isClosed_le continuous_const ?_
    simp only [vecDot, matVecMul]
    fun_prop
  have hm : Measurable fun ω ↦ (fun a b ↦ (J : ℝ)⁻¹ * ∑ i, X i ω a b : Fin d → Fin d → ℝ) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hX i))).const_mul _
  convert hm hcl.measurableSet using 1
  ext ω
  have he : (J : ℝ)⁻¹ • ∑ i, X i ω = (fun a b ↦ (J : ℝ)⁻¹ * ∑ i, X i ω a b : Fin d → Fin d → ℝ) := by
    ext a b
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Set.mem_ofPred_eq, he]
  rfl

/-- `M^S_W(E)` is `𝓕_{≤w}(W̄)`-measurable. -/
theorem measurable_windowPart {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M) {S : Set (EReal × EReal)} (hS : MeasurableSet S)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hE : IsEnergyMeasure M 0 μ)
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (s₀ : ℕ) (r : ℤ) (q ρ : Vec d) (i : ℕ)
    {E : Set (Vec d)} (hEm : MeasurableSet E) :
    Measurable[sigmaLE M (r - s₀) (closure (cube (windowCentre s₀ r q ρ i) (r - s₀)))]
      fun ω ↦ windowPart γ S μ hμ s₀ r q ρ i ω E :=
  @measurable_dimRestrict d S _ (sigmaLE M (r - s₀) (closure (cube (windowCentre s₀ r q ρ i) (r - s₀))))
    (fun ω ↦ μ (freshEnv γ (windowCentre s₀ r q ρ i) (r - s₀) ω)) (fun _ ↦ hμ _)
    (fun _ hF ↦ measurable_freshMeasure M hM hc hrot hE _ _ hF) hS E hEm

/-- The `σ`-algebra of a block. -/
private theorem measurableSet_freshTest {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M) {S : Set (EReal × EReal)} (hS : MeasurableSet S)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hE : IsEnergyMeasure M 0 μ)
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) {Z : Set (VectorMeasure (Vec d) (Mat d))}
    (hZ : ∀ (m : MeasurableSpace (ℤ → ShellField d))
      (A' : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)),
        (∀ ω E, MeasurableSet E → A' ω E = A' ω (E ∩ closure (cube 0 0))) →
        (∀ E, MeasurableSet E → Measurable[m] fun ω ↦ A' ω E) → MeasurableSet[m] {ω | A' ω ∈ Z})
    (β η : ℝ) (J s₀ : ℕ) (r : ℤ) (q ρ : Vec d) :
    MeasurableSet[sigmaLE M (r - s₀) (⋃ i : Fin J, closure (cube (windowCentre s₀ r q ρ i) (r - s₀)))]
      {ω | FreshTest M S μ hμ Z β η J s₀ r q ρ ω} := by
  obtain rfl : M.gamma = γ := hM.1
  set U := ⋃ i : Fin J, closure (cube (windowCentre s₀ r q ρ i) (r - s₀))
  have hU (i : Fin J) : closure (cube (windowCentre s₀ r q ρ i) (r - s₀)) ⊆ U :=
    Set.subset_iUnion (fun i : Fin J ↦ closure (cube (windowCentre s₀ r q ρ i) (r - s₀))) i
  have hP (i : Fin J) {E : Set (Vec d)} (hEm : MeasurableSet E) :
      Measurable[sigmaLE M (r - s₀) U] fun ω ↦ windowPart M.gamma S μ hμ s₀ r q ρ i ω E :=
    (measurable_windowPart M hM hc hrot hS hE hμ s₀ r q ρ i hEm).mono (Weighted.wtSigmaLE_mono M le_rfl (hU i)) le_rfl
  have h1 : MeasurableSet[sigmaLE M (r - s₀) U] (⋂ i : Fin J,
      ({ω | windowPart M.gamma S μ hμ s₀ r q ρ i ω ∈ Z} ∩
        {ω | cubeError M (r - s₀) (windowCentre s₀ r q ρ i) (r - s₀) (1 / 32) ω ≤ η})) := by
    refine @MeasurableSet.iInter _ _ (sigmaLE M (r - s₀) U) _ _ fun i ↦
      @MeasurableSet.inter _ (sigmaLE M (r - s₀) U) _ _ (hZ _ _ (fun ω E hEm ↦ ?_)
        fun E hEm ↦ hP i hEm) ?_
    · exact dimRestrict_inter (hμ _) hS hEm isClosed_closure.measurableSet
        ((TwoLevel.chainA_cube_subset 0 (by norm_num)).trans subset_closure)
    · have h := Readout.measurable_cutoff_centered_error M (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
        (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (windowCentre s₀ r q ρ i)
        (windowCentre s₀ r q ρ i) (r - s₀) (r - s₀) (le_refl (r - s₀)) (le_refl (r - s₀)) (U := U)
        (by rw [compare_rotCube_one]; exact hU i) (by rw [compare_rotCube_one]; exact hU i)
        (s := 1 / 32) (by norm_num) (Annealed.sigmaBar M (r - s₀)).2
      have h' : Measurable[sigmaLE M (r - s₀) U]
          fun ω ↦ cubeError M (r - s₀) (windowCentre s₀ r q ρ i) (r - s₀) (1 / 32) ω := by
        simp only [cubeError, Root.rootCutoffShift, ite_eq_left le_rfl]
        exact h
      exact h' measurableSet_Iic
  have h2 := @measurableSet_average d _ (sigmaLE M (r - s₀) U) J
    (fun i ω ↦ windowPart M.gamma S μ hμ s₀ r q ρ i ω Set.univ) (fun i ↦ hP i .univ) β
  convert @MeasurableSet.inter _ (sigmaLE M (r - s₀) U) _ _ h1 h2 using 1
  ext ω
  simp only [FreshTest, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_iff]

/-- **The compact set `𝒵_S` and the count of test (i).** The event of the test is measurable for the shells on its
windows. -/
theorem exists_fresh_failures (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ β : ℝ, 0 < β ∧ ∀ δ : ℝ, 0 < δ → ∃ J : ℕ, 0 < J ∧ ∀ η : ℝ, 0 < η → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
        IsWeakSeqCompact Z ∧ ∀ (ν : {v : ℝ // 0 < v}) (s₀ : ℕ),
        (∀ (r : ℤ) (q ρ : Vec d), MeasurableSet[sigmaLE ({ M with nu := ν.1, nu_pos := ν.2 } : ABKModel d) (r - s₀)
          (⋃ i : Fin J, closure (cube (windowCentre s₀ r q ρ i) (r - s₀)))]
            {ω | FreshTest { M with nu := ν.1, nu_pos := ν.2 } S μ hμ Z β η J s₀ r q ρ ω}) ∧
        (45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ → ∀ (k : ℕ) (r : Fin k → ℤ) (q ρ : Fin k → Vec d),
        (∀ j j', j < j' → r j' ≤ r j ∧ cube (q j') (r j') ⊆ cube (ρ j) (r j - 1)) → ∀ n : ℕ,
        open Classical in
        M.P.toMeasure {ω | n ≤ (Finset.univ.filter fun j ↦ ¬ FreshTest
          { M with nu := ν.1, nu_pos := ν.2 } S μ hμ Z β η J s₀ (r j) (q j) (ρ j) ω).card} ≤
          2 ^ k * ENNReal.ofReal δ ^ n) := by
  obtain ⟨β, γ₁, hβ, hγ₁, H₁⟩ := exists_average_dimRestrict d hd cstar hcstar
  refine ⟨β, hβ, fun δ hδ ↦ ?_⟩
  obtain ⟨J, hJ, H₁⟩ := H₁ (δ / 4) (by positivity)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨J, hJ, fun η hη ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_error_prob_le d hd cstar hcstar hη (δ := δ / (4 * J)) (by positivity)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hE hμ S hS half ↦ ?_⟩
  have hsupp (ω : ℤ → ShellField d) (E : Set (Vec d)) (hEm : MeasurableSet E) :=
    dimRestrict_inter (hμ ω) hS hEm (isClosed_closure (s := cube (0 : Vec d) 0)).measurableSet
      ((TwoLevel.chainA_cube_subset 0 (by norm_num)).trans subset_closure)
  have hAm (E : Set (Vec d)) (hEm : MeasurableSet E) :
      Measurable fun ω ↦ dimRestrict S (μ ω) (hμ ω) E := measurable_dimRestrict hμ hE.2.1 hS hEm
  obtain ⟨Z, hZr, hZc, hZp, hZm⟩ := exists_isWeakSeqCompact M.P.toMeasure
    (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure
    (fun ω ↦ posSemidef_dimRestrict (hμ ω) hS) hsupp hAm
    (δ := ENNReal.ofReal (δ / (4 * J))) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨Z, hZr, hZc, fun ν s₀ ↦ ?_⟩
  let M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  have hM' : IsShellModel M' γ cstar := hM
  have hrot' : IsRotationInvariant M' := hrot
  have hE' : IsEnergyMeasure M' 0 μ := hE
  have hmeas := measurableSet_freshTest M' hM' hcstar.1 hrot' hS hE' hμ hZm β η J s₀
  refine ⟨hmeas, fun hs k r q ρ hnest n ↦ ?_⟩
  let W (j : Fin k) (i : ℕ) := closure (cube (windowCentre s₀ (r j) (q j) (ρ j) i) (r j - s₀))
  let U (j : Fin k) := ⋃ i : Fin J, W j i
  have h3 (a b : ℤ) (h : a ≤ b) : (3 : ℝ) ^ a ≤ 3 ^ b := zpow_le_zpow_right₀ (by norm_num) h
  have hsd (a b : ℤ) (h : a ≤ b) : Real.sqrt d * (3 : ℝ) ^ a ≤ 2 * Real.sqrt d * 3 ^ b := by
    have h1 := mul_le_mul_of_nonneg_left (h3 a b h) (Real.sqrt_nonneg d)
    have h2 : 0 ≤ Real.sqrt d * (3 : ℝ) ^ b := by positivity
    linarith only [h1, h2]
  have hlt (j j' : Fin k) (hj : j < j') : ∀ x ∈ U j, ∀ y ∈ U j',
      Real.sqrt d * (3 : ℝ) ^ min (r j - s₀) (r j' - s₀) ≤ vecNorm (x - y) := by
    intro x hx y hy
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨i', hy⟩ := Set.mem_iUnion.1 hy
    exact (hsd _ _ (min_le_left _ _)).trans (le_vecNorm_window_child hs (r j) (q j) (ρ j) i.2 hx
      (subset_closure ((hnest j j' hj).2 (closure_window_subset hs (r j') (q j') (ρ j') i'.2 hy))))
  have hind := iIndep_sigmaLE M' hM' (fun j ↦ r j - s₀) U
    (fun j ↦ MeasurableSet.iUnion fun i ↦ isClosed_closure.measurableSet) fun j j' hne x hx y hy ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt j j' h x hx y hy
      · have h1 := hlt j' j h y hy x hx
        rw [min_comm] at h1
        exact h1.trans_eq (norm_sub_rev (WithLp.toLp 2 y) (WithLp.toLp 2 x))
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_failures_le (μ := M'.P.toMeasure) (m := fun j ↦ ⨆ k ≤ r j - s₀, ⨆ x ∈ U j,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) (fun j ↦ iSup₂_le fun l _ ↦ iSup₂_le fun x _ ↦
    ((ShellField.measurable_eval x).comp (measurable_pi_apply l)).comap_le) hind
    (E := fun j ↦ {ω | ¬ FreshTest M' S μ hμ Z β η J s₀ (r j) (q j) (ρ j) ω})
    (fun j ↦ @MeasurableSet.compl _ _ (sigmaLE M' (r j - s₀) (U j))
      (hmeas (r j) (q j) (ρ j)))
    (q := ENNReal.ofReal δ) (fun j ↦ ?_) n).trans_eq (by rw [Fintype.card_fin]))
  · rw [Set.mem_ofPred_eq] at hω ⊢
    convert hω
    exact Iff.rfl
  -- the probability of one failure
  have hT (i : ℕ) := measurePreserving_freshEnv M' hM' hcstar.1 hrot'
    (windowCentre s₀ (r j) (q j) (ρ j) i) (r j - s₀)
  have hp₁ (i : Fin J) : M.P.toMeasure {ω | windowPart γ S μ hμ s₀ (r j) (q j) (ρ j) i ω ∉ Z} ≤
      ENNReal.ofReal (δ / (4 * J)) := by
    have hm : MeasurableSet {ω | dimRestrict S (μ ω) (hμ ω) ∉ Z} := (hZm _ _ hsupp hAm).compl
    exact ((hT i).measure_preimage hm.nullMeasurableSet).trans_le hZp.le
  have hp₂ (i : Fin J) := H₂ γ hγ (hle.trans (min_le_right _ _)) M' hM' hrot'
    (windowCentre s₀ (r j) (q j) (ρ j) i) (r j - s₀)
  have hI : iIndepFun (fun (i : Fin J) ω ↦ windowPart γ S μ hμ s₀ (r j) (q j) (ρ j) i ω Set.univ)
      M.P.toMeasure := by
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le (iIndep_sigmaLE M' hM' (fun _ : Fin J ↦ r j - s₀) (fun i ↦ W j i)
      (fun i ↦ isClosed_closure.measurableSet) fun i i' hne x hx y hy ↦ ?_) fun i ↦
        (measurable_windowPart M' hM' hcstar.1 hrot' hS hE' hμ s₀ (r j) (q j) (ρ j) i .univ).comap_le
    exact (hsd _ _ (min_le_left _ _)).trans
      (le_vecNorm_window_window s₀ (r j) (q j) (ρ j) (Fin.val_injective.ne hne) hx hy)
  have hp₃ : M'.P.toMeasure {ω | ¬ ∀ ξ : Vec d, β * vecNormSq ξ ≤ vecDot ξ (matVecMul ((J : ℝ)⁻¹ •
      ∑ i : Fin J, windowPart γ S μ hμ s₀ (r j) (q j) (ρ j) i ω Set.univ) ξ)} ≤
        ENNReal.ofReal (δ / 4) := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hE hμ S hS half
    (fun i ↦ freshEnv γ (windowCentre s₀ (r j) (q j) (ρ j) i) (r j - s₀)) (fun i ↦ hT i) hI
  obtain rfl : M.gamma = γ := hM.1
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le (μ := M'.P.toMeasure)
    ((⋃ i : Fin J, {ω | windowPart M.gamma S μ hμ s₀ (r j) (q j) (ρ j) i ω ∉ Z}) ∪
      ⋃ i : Fin J, {ω | ¬ cubeError M' (r j - s₀) (windowCentre s₀ (r j) (q j) (ρ j) i) (r j - s₀)
        (1 / 32) ω ≤ η}) _).trans (add_le_add (measure_union_le _ _) hp₃)
    |>.trans ?_)
  · by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq, not_not] at h
    exact hω ⟨fun i hi ↦ ⟨h.1.1 ⟨i, hi⟩, h.1.2 ⟨i, hi⟩⟩, h.2⟩
  · have hsum : ∑ _i : Fin J, ENNReal.ofReal (δ / (4 * J)) = ENNReal.ofReal (δ / 4) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      congr 1
      field_simp
    refine (add_le_add (add_le_add ((measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hp₁ i).trans_eq hsum)) ((measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hp₂ i).trans_eq hsum))) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hδ])

end ScalarMultifractal.One.Blocks
