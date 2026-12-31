module

public import IntermittentField.Genealogy.Descent.Descent
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Stat
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # Lemma 9.1(3): the start-up estimate for the outer cube (`06:31`)

Choose `s' ≥ n + 2 + (j₁ - 1) h` with `s - s' ∈ hℕ` and `s' - n - 2 ≤ j₁ h`; `block_mean_startup` for the cells
`□_{s'-2}` (moved to `□_{s-2}` by stationarity) and Lemma 9.1(2) give `C (1 + (s - n)/h)² γ h`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem gndesc_mem_cube_iff {p x : Fin d → ℝ} {l : ℤ} :
    p ∈ cube x l ↔ ∀ i, |p i - x i| < (3 : ℝ) ^ l / 2 := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The cells of scale `n` contained in `□_k` are the cells with centres in `□_k`. -/
theorem gndesc_cellIndex_eq {n k : ℤ} (hnk : n ≤ k) :
    {y : Fin d → ℤ | cube (latticePt n y) n ⊆ cube 0 k} = cellIndex d n k := by
  ext y
  have hA : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hk : (3 : ℝ) ^ k = 3 ^ n * (((3 : ℤ) ^ (k - n).toNat : ℤ) : ℝ) := by
    have : (((3 : ℤ) ^ (k - n).toNat : ℤ) : ℝ) = (3 : ℝ) ^ (k - n) := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this, ← zpow_add₀ (by norm_num)]
    ring_nf
  simp only [Set.mem_ofPred_eq, cellIndex, mem_openCubeSet_originCube_iff, Set.subset_def,
    gndesc_mem_cube_iff]
  constructor
  · intro h i
    have := h (latticePt n y) (fun i ↦ by simpa using hA) i
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, abs_lt] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · intro h p hp i
    have hi := h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have hpi := hp i
    set m := (3 : ℤ) ^ (k - n).toNat with hm
    have h2 : 2 * |y i| < m := by
      have : |(y i : ℝ)| * 3 ^ n < (m : ℝ) * 3 ^ n / 2 := by
        rw [← abs_of_pos hA, ← abs_mul, abs_of_pos hA]
        rw [abs_lt]
        constructor <;> nlinarith [hi.1, hi.2, hk]
      have : 2 * |(y i : ℝ)| < m := by nlinarith
      exact_mod_cast this
    have h3 : 2 * |(y i : ℝ)| + 1 ≤ m := by exact_mod_cast (by omega : 2 * |y i| + 1 ≤ m)
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero] at hpi ⊢
    rw [abs_lt] at hpi ⊢
    have : |(y i : ℝ)| * 3 ^ n * 2 + 3 ^ n ≤ 3 ^ k := by rw [hk]; nlinarith
    have hy := abs_le.1 (le_refl |(y i : ℝ)|)
    constructor <;> nlinarith [abs_nonneg (y i : ℝ), le_abs_self (y i : ℝ), neg_abs_le (y i : ℝ), hpi.1, hpi.2]

/-- The average over a set depends on the set only through the function of the point. -/
theorem gndesc_cellAvg_congr_set {S S' : Set (Fin d → ℤ)} (h : S = S') (F : (Fin d → ℤ) → ℝ) :
    cellAvg S (fun y ↦ F y) = cellAvg S' (fun y ↦ F y) := by
  subst h
  rfl

/-- The average of a sum is the sum of the averages. -/
theorem gndesc_cellAvg_add {S : Set (Fin d → ℤ)} (hS : S.Finite) (f g : S → ℝ) :
    cellAvg S (fun y ↦ f y + g y) = cellAvg S f + cellAvg S g := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_div]

/-- `|U + V|_F² ≤ 2 (|U|_F² + |V|_F²)`. -/
theorem gndesc_matInner_add2_le (U V : Mat d) :
    matInner (U + V) (U + V) ≤ 2 * (matInner U U + matInner V V) := by
  simp only [FirstOrder.dec_matInner_eq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  nlinarith [sq_nonneg (U a b - V a b)]

/-- Pointwise form of the combination: `|X - 1|² ≤ 2|X - Y|² + 2|Y - 1|²`, averaged. -/
theorem gndesc_cellAvg_start_le {S : Set (Fin d → ℤ)} (hS : S.Finite) (X Y : S → Mat d) :
    cellAvg S (fun y ↦ matInner (X y - 1) (X y - 1)) ≤
      2 * (cellAvg S (fun y ↦ matInner (X y - Y y) (X y - Y y)) +
        cellAvg S (fun y ↦ matInner (Y y - 1) (Y y - 1))) := by
  rw [← gndesc_cellAvg_add hS, ← gndesc_cellAvg_const_mul hS]
  refine gndesc_cellAvg_mono hS fun y ↦ ?_
  have := gndesc_matInner_add2_le (X y - Y y) (Y y - 1)
  rwa [sub_add_sub_cancel] at this

/-- Stationarity for the second term: the cells of `□_{s-2}` carry the same expectation as those of `□_{s'-2}`. -/
theorem gndesc_start_stat (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n s s' : ℤ} (hn : n + 2 ≤ s') (hs : s' ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω - 1)
        (cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω - 1))
        ∂M.P.toMeasure =
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s' - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1)
        (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure := by
  have hG : Measurable fun p : Mat d × Mat d ↦ matInner (p.1 - 1) (p.1 - 1) := by
    simp only [FirstOrder.dec_matInner_eq, Matrix.sub_apply]; fun_prop
  refine (gndesc_lintegral_cellAvg_descent d hd cstar γ hcstar M hM hRot (n := n) (a := s') (b := s')
    (l := s - 2) hn hn le_rfl (by omega) (G := fun p ↦ matInner (p.1 - 1) (p.1 - 1)) hG
    fun _ ↦ gndesc_matInner_self_nonneg _).trans (lintegral_congr fun ω ↦ ?_)
  congr 2
  funext y
  rw [gndesc_descentCentre_zero (by omega) y.2]

/-- The first term is a.e. measurable. -/
theorem gndesc_start_aemeasurable (d : ℕ) [NeZero d] (M : ABKModel d) {n s s' : ℤ} (hn : n + 2 ≤ s')
    (hs : s' ≤ s) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)))
      M.P.toMeasure := by
  have hmeas : ∀ y : cellIndex d n (s - 2), MeasurableSet (cube (latticePt n (y : Fin d → ℤ)) n) :=
    fun y ↦ (cube_isDomain _ _).1.measurableSet
  have aX : ∀ y : cellIndex d n (s - 2), AEMeasurable (cubeMatrix M.nu_pos s 0
      (cube (latticePt n (y : Fin d → ℤ)) n)) M.P.toMeasure := fun y ↦
    gndesc_aemeasurable_cubeMatrix M s _ (hmeas y) (by
      have hy : (y : Fin d → ℤ) - 0 ∈ cellIndex d n (s - 2) := by simp
      have hl : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
      simpa only [hl] using (gndesc_cell_subset (x := 0) (by omega) hy).2)
  have aY : ∀ y : cellIndex d n (s - 2), AEMeasurable (cubeMatrix M.nu_pos s'
      (descentCentre n s' y) (cube (latticePt n (y : Fin d → ℤ)) n)) M.P.toMeasure := fun y ↦
    gndesc_aemeasurable_cubeMatrix M s' _ (hmeas y)
      (gndesc_cube_subset_descentCentre (by omega) (by omega) y.2)
  exact (gndesc_aemeasurable_cellAvg (finite_cellIndex d n (s - 2)) fun y ↦
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_add_sub (aX y) (aY y)).2).ennreal_ofReal

/-- `E 2(A + B) ≤ 2(a + b)` from `E A ≤ a`, `E B ≤ b`, `A` a.e. measurable. -/
theorem gndesc_lintegral_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F A B : Ω → ℝ} {a b : ℝ}
    (hF : ∀ ω, F ω ≤ 2 * (A ω + B ω)) (hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (A ω)) μ)
    (hD : ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ ≤ ENNReal.ofReal a)
    (hS : ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ ≤ ENNReal.ofReal b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal (2 * (a + b)) := by
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * (A ω + B ω)) ∂μ := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hF ω)
    _ = ∫⁻ ω, 2 * (ENNReal.ofReal (A ω) + ENNReal.ofReal (B ω)) ∂μ :=
        lintegral_congr fun ω ↦ by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (hA0 ω) (hB0 ω)]
          simp
    _ = 2 * (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hm]
    _ ≤ 2 * (ENNReal.ofReal a + ENNReal.ofReal b) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add ha hb]; simp

/-- Combination: `|𝔹_s - Id|² ≤ 2|𝔹_s - 𝔹_{W_{s'}}|² + 2|𝔹_{W_{s'}} - Id|²`, with stationarity for the second term. -/
theorem gndesc_start_combine (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n s s' : ℤ} (hn : n + 2 ≤ s') (hs : s' ≤ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
          (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure ≤ ENNReal.ofReal a)
    (hS : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s' - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1)
          (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure ≤
        ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)
          (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 * (a + b)) := by
  have hS' := (gndesc_start_stat d hd cstar γ hcstar M hM hRot hn hs).trans_le hS
  have hm := gndesc_start_aemeasurable d M hn hs
  have hS0 := finite_cellIndex d n (s - 2)
  have hnn : ∀ F : cellIndex d n (s - 2) → ℝ, (∀ y, 0 ≤ F y) →
      0 ≤ cellAvg (cellIndex d n (s - 2)) F := fun F hF ↦
    div_nonneg (finsum_nonneg fun y ↦ hF y) (Nat.cast_nonneg _)
  have hle := fun ω ↦ gndesc_cellAvg_start_le hS0
    (fun y ↦ cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)
    (fun y ↦ cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
  refine gndesc_lintegral_two hle ?_ ?_ ?_ ha hb ?_ ?_
  · exact hm
  · exact hD
  · exact hS'
  · exact fun ω ↦ hnn _ fun y ↦ gndesc_matInner_self_nonneg _
  · exact fun ω ↦ hnn _ fun y ↦ gndesc_matInner_self_nonneg _

/-- **Lemma 9.1(3)** (`06:31`): `E ⨍_Q |𝔹_{□_s,Q} - Id|² ≤ C (1 + (s - n)/h)² γ h`. -/
theorem gndesc_start (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n s : ℤ, n ≤ s - 2 → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    height M.nu γ cstar s n ≤ T →
      haveI := neZero_of_model M
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)
          (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (1 + ((s - n : ℤ) : ℝ) / blockLength κ γ) ^ 2 * (γ * blockLength κ γ)) := by
  obtain ⟨Hs, hHs, J₁, H1⟩ := gndesc_descent d hd cstar hcstar κ hκ T
  obtain ⟨J₁', Hst⟩ := block_mean_startup d hd cstar hcstar κ hκ
  refine ⟨Hs, hHs, max J₁ J₁', fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C₁, γ₁, hγ₁, H2⟩ := H1 J j₀ j₁ (le_trans (le_max_left _ _) hJ) hJ1 hj₀ hj₁
  obtain ⟨C₂, γ₂, hγ₂, H3⟩ := Hst J j₀ j₁ (le_trans (le_max_right _ _) hJ) hJ1 hj₀ hj₁
  refine ⟨2 * (max C₁ 0 + max C₂ 0), min γ₁ γ₂, lt_min hγ₁ hγ₂,
    fun R hR γ hγ hγ0 hh M hM hRot n s hns hϱ hT ↦ ?_⟩
  have := neZero_of_model M
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by nlinarith
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have hγ1 : γ ≤ γ₁ := hγ0.trans (min_le_left _ _)
  have hγ2 : γ ≤ γ₂ := hγ0.trans (min_le_right _ _)
  set h := blockLength κ γ with hhd
  have hj1 : (1 : ℤ) ≤ j₁ := by omega
  have hh0 : (0 : ℤ) ≤ h := by omega
  have ht : 0 ≤ ((j₁ : ℤ) - 1) * h := mul_nonneg (by omega) hh0
  obtain ⟨s', N, hsN, hub, hcase, hn⟩ : ∃ (s' : ℤ) (N : ℕ), s = s' + N * h ∧ s' - n - 2 ≤ j₁ * h ∧
      (n + 2 + ((j₁ : ℤ) - 1) * h ≤ s' ∨ N = 0) ∧ n + 2 ≤ s' := by
    by_cases hc : s < n + 2 + ((j₁ : ℤ) - 1) * h
    · exact ⟨s, 0, by simp, by nlinarith, Or.inr rfl, by omega⟩
    · have hd0 : 0 ≤ (s - (n + 2 + ((j₁ : ℤ) - 1) * h)) / h := Int.ediv_nonneg (by omega) hh0
      have h1 := Int.emod_add_mul_ediv (s - (n + 2 + ((j₁ : ℤ) - 1) * h)) h
      have h2 := Int.emod_nonneg (s - (n + 2 + ((j₁ : ℤ) - 1) * h)) (by omega : h ≠ 0)
      have h3 := Int.emod_lt_of_pos (s - (n + 2 + ((j₁ : ℤ) - 1) * h)) (by omega : 0 < h)
      refine ⟨n + 2 + ((j₁ : ℤ) - 1) * h + (s - (n + 2 + ((j₁ : ℤ) - 1) * h)) % h,
        ((s - (n + 2 + ((j₁ : ℤ) - 1) * h)) / h).toNat, ?_, ?_, Or.inl (by omega), by omega⟩
      · rw [Int.toNat_of_nonneg hd0]; linarith
      · nlinarith
  have hh0' : (0 : ℝ) < h := by positivity
  have hNh : 0 ≤ (N : ℤ) * h := mul_nonneg (Nat.cast_nonneg N) hh0
  have hsle : s' ≤ s := by omega
  have hpos : 0 < γ * h := by positivity
  have hD0 : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
          (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (C₁ * N ^ 2 * (γ * h)) := by
    rcases hcase with hge | hN
    · exact H2 R hR γ hγ hγ1 hh M hM hRot n s s' N hϱ hsN hge hT
    · subst hN
      have hss : s' = s := by simpa using hsN.symm
      subst hss
      refine le_trans (lintegral_mono fun ω ↦ ?_) (by simp : ∫⁻ _ : ℤ → ShellField d, 0 ∂M.P.toMeasure ≤ _)
      refine le_trans (ENNReal.ofReal_le_ofReal (gndesc_cellAvg_mono (finite_cellIndex d n (s' - 2))
        (g := fun _ ↦ 0) fun y ↦ ?_)) (by simp [cellAvg])
      rw [gndesc_descentCentre_zero (by omega) y.2, sub_self]
      exact (by simp [FirstOrder.dec_matInner_eq])
  have hl0 : latticePt (s' - 2) (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have hSeq : {y : Fin d → ℤ | cube (latticePt n y) n ⊆ cube (latticePt (s' - 2) (0 : Fin d → ℤ)) (s' - 2)} =
      cellIndex d n (s' - 2) := by
    rw [hl0]
    exact gndesc_cellIndex_eq (by omega)
  have hS0 : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s' - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1)
          (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C₂ * γ * h) := by
    have := (H3 γ hγ hγ2 M hM hRot s' 0 n (by omega)).2.2.2 (by omega)
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) this
    congr 1
    rw [← gndesc_cellAvg_congr_set hSeq (fun y ↦ matInner (cubeMatrix M.nu_pos s' 0
      (cube (latticePt n y) n) ω - 1) (cubeMatrix M.nu_pos s' 0 (cube (latticePt n y) n) ω - 1))]
    simp only [hl0]
  have hD := hD0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg _)) hpos.le))
  have hS := hS0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hγ.le) hh0'.le))
  refine (gndesc_start_combine d hd cstar γ hcstar M hM hRot hn hsle (by positivity) (by positivity)
    hD hS).trans (ENNReal.ofReal_le_ofReal ?_)
  have hNx : (N : ℝ) ≤ ((s - n : ℤ) : ℝ) / h := by
    rw [le_div_iff₀ (by positivity)]
    have : (N : ℤ) * h ≤ s - n := by omega
    exact_mod_cast this
  have hx : (N : ℝ) ^ 2 ≤ (1 + ((s - n : ℤ) : ℝ) / h) ^ 2 := by
    have : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hx1 : (1 : ℝ) ≤ (1 + ((s - n : ℤ) : ℝ) / h) ^ 2 := by
    have : (0 : ℝ) ≤ ((s - n : ℤ) : ℝ) / h := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ s - n)) (by positivity)
    nlinarith
  have c3 := le_max_right C₁ 0
  have c4 := le_max_right C₂ 0
  have e1 : max C₁ 0 * N ^ 2 * (γ * h) ≤ max C₁ 0 * (1 + ((s - n : ℤ) : ℝ) / h) ^ 2 * (γ * h) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx c3) hpos.le
  have e2 : max C₂ 0 * γ * h ≤ max C₂ 0 * (1 + ((s - n : ℤ) : ℝ) / h) ^ 2 * (γ * h) := by
    have := mul_le_mul_of_nonneg_left hx1 c4
    nlinarith [mul_nonneg c4 hpos.le]
  nlinarith [e1, e2]

end IntermittentField
