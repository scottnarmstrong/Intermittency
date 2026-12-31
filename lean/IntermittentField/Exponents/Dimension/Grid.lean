module

public import IntermittentField.Exponents.Dimension.Kernel

/-!
# Pairs at distance `3^{-(n+2)}`, the squares of the cell masses and the energy integral

For a measure `τ` on `Vec d`, the `τ ⊗ τ`-measure of `{‖x - y‖_∞ ≤ 3^{-(n+2)}}` is at most
`3^d ∑_z τ(H_z)^2`, the sum over the half-open cells `H_z` of side `3^{-(n+2)}`
(`sections/08-exponents.tex:314`: "a cell has at most `3^d` such neighbours"); hence
`∬ |x - y|^{-α} dτ dτ ≤ 3^{2α} τ(univ)^2 + 3^α 3^d ∑_n 3^{α(n+2)} ∑_z τ(H_{n,z})^2`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open scoped ENNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

/-- The half-open cell of side `3^{-(n+2)}` centred at `3^{-(n+2)} z`. -/
@[expose] def hcell (d n : ℕ) (z : Fin d → ℤ) : Set (Vec d) :=
  Set.univ.pi fun i => Set.Ico (((3 : ℝ) ^ (n + 2))⁻¹ * (z i - 1 / 2))
    (((3 : ℝ) ^ (n + 2))⁻¹ * (z i + 1 / 2))

theorem measurableSet_hcell (n : ℕ) (z : Fin d → ℤ) : MeasurableSet (hcell d n z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem floor_aux (ρ t : ℝ) (hρ : 0 < ρ) :
    ρ * (⌊t / ρ + 1 / 2⌋ - 1 / 2) ≤ t ∧ t < ρ * (⌊t / ρ + 1 / 2⌋ + 1 / 2) := by
  have h1 := Int.floor_le (t / ρ + 1 / 2)
  have h2 := Int.lt_floor_add_one (t / ρ + 1 / 2)
  have e : ρ * (t / ρ) = t := by field_simp
  have a := mul_le_mul_of_nonneg_left h1 hρ.le
  have b := mul_lt_mul_of_pos_left h2 hρ
  constructor <;> linarith

/-- Two points of a shell lie in equal or adjacent cells. -/
theorem exists_hcell_of_mem_shell {n : ℕ} {x y : Vec d} (h : (x, y) ∈ shell d n) :
    ∃ z : Fin d → ℤ, ∃ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-1 : ℤ) 1,
      x ∈ hcell d n z ∧ y ∈ hcell d n (z + k) := by
  set ρ : ℝ := ((3 : ℝ) ^ (n + 2))⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hxy : ∀ i, |x i - y i| ≤ ρ := fun i => by
    have := norm_le_pi_norm (x - y) i
    simpa [Real.norm_eq_abs] using this.trans h
  refine ⟨fun i => ⌊x i / ρ + 1 / 2⌋, fun i => ⌊y i / ρ + 1 / 2⌋ - ⌊x i / ρ + 1 / 2⌋, ?_, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    have h1 := Int.floor_le (x i / ρ + 1 / 2)
    have h2 := Int.lt_floor_add_one (x i / ρ + 1 / 2)
    have h3 := Int.floor_le (y i / ρ + 1 / 2)
    have h4 := Int.lt_floor_add_one (y i / ρ + 1 / 2)
    have hd := abs_le.1 (hxy i)
    have e1 : (x i - y i) / ρ ≤ 1 := by rw [div_le_one hρ0]; linarith
    have e2 : -1 ≤ (x i - y i) / ρ := by rw [le_div_iff₀ hρ0]; linarith
    have e3 : (x i - y i) / ρ = x i / ρ - y i / ρ := sub_div _ _ _
    simp only [Finset.mem_Icc]
    constructor
    · have : (⌊y i / ρ + 1 / 2⌋ : ℝ) - ⌊x i / ρ + 1 / 2⌋ > -2 := by linarith
      have : (⌊y i / ρ + 1 / 2⌋ - ⌊x i / ρ + 1 / 2⌋ : ℤ) > -2 := by exact_mod_cast this
      lia
    · have : (⌊y i / ρ + 1 / 2⌋ : ℝ) - ⌊x i / ρ + 1 / 2⌋ < 2 := by linarith
      have : (⌊y i / ρ + 1 / 2⌋ - ⌊x i / ρ + 1 / 2⌋ : ℤ) < 2 := by exact_mod_cast this
      lia
  · intro i _
    have := floor_aux ρ (x i) hρ0
    exact ⟨by simpa [← hρ] using this.1, by simpa [← hρ] using this.2⟩
  · intro i _
    have := floor_aux ρ (y i) hρ0
    simp only [Pi.add_apply, add_sub_cancel]
    exact ⟨by simpa [← hρ] using this.1, by simpa [← hρ] using this.2⟩

private theorem lintegral_sum_tsum {X : Type*} [MeasurableSpace X] (τ : Measure X)
    (K : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → (Fin d → ℤ) → X → ℝ≥0∞)
    (hf : ∀ k z, Measurable (f k z)) :
    ∫⁻ x, ∑ k ∈ K, ∑' z, f k z x ∂τ = ∑ k ∈ K, ∑' z, ∫⁻ x, f k z x ∂τ := by
  rw [lintegral_finsetSum _ fun k _ => Measurable.tsum fun z => hf k z]
  exact Finset.sum_congr rfl fun k _ => lintegral_tsum fun z => (hf k z).aemeasurable

private theorem ennreal_two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  have := two_mul_le_add_sq a b
  rw [← mul_assoc]
  exact_mod_cast this

private theorem tsum_mul_shift_le (a : (Fin d → ℤ) → ℝ≥0∞) (k : Fin d → ℤ) :
    ∑' z, a z * a (z + k) ≤ ∑' z, a z ^ 2 := by
  have h2 : (2 : ℝ≥0∞) * ∑' z, a z * a (z + k) ≤ 2 * ∑' z, a z ^ 2 := by
    calc (2 : ℝ≥0∞) * ∑' z, a z * a (z + k) = ∑' z, 2 * (a z * a (z + k)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' z, (a z ^ 2 + a (z + k) ^ 2) :=
          ENNReal.tsum_le_tsum fun z => ennreal_two_mul_le _ _
      _ = ∑' z, a z ^ 2 + ∑' z, a (z + k) ^ 2 := ENNReal.tsum_add
      _ = 2 * ∑' z, a z ^ 2 := by
          rw [two_mul, show ∑' z, a (z + k) ^ 2 = ∑' z, a z ^ 2 from
            (Equiv.addRight k).tsum_eq fun z => a z ^ 2]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-- The mass of the pairs at distance `≤ 3^{-(n+2)}` is at most `3^d` times the sum of the squares
of the masses of the cells. -/
theorem lintegral_shell_le (τ : Measure (Vec d)) [SFinite τ] (n : ℕ) :
    ∫⁻ x, ∫⁻ y, (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ∂τ ∂τ ≤
      3 ^ d * ∑' z, τ (hcell d n z) ^ 2 := by
  set K : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-1 : ℤ) 1 with hK
  have hcard : K.card = 3 ^ d := by simp [hK, Fintype.card_piFinset]
  have hpt : ∀ x y : Vec d, (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ≤
      ∑ k ∈ K, ∑' z, (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x * (hcell d n (z + k)).indicator (1 : Vec d → ℝ≥0∞) y := by
    intro x y
    by_cases h : (x, y) ∈ shell d n
    · obtain ⟨z, k, hk, hx, hy⟩ := exists_hcell_of_mem_shell h
      rw [Set.indicator_of_mem h]
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑' z, (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x *
        (hcell d n (z + k)).indicator (1 : Vec d → ℝ≥0∞) y) (fun _ _ => zero_le) hk)
      refine le_trans ?_ (ENNReal.le_tsum z)
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem h]
  have hm : ∀ z, Measurable fun x : Vec d => (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x := fun z =>
    measurable_one.indicator (measurableSet_hcell n z)
  calc ∫⁻ x, ∫⁻ y, (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ∂τ ∂τ
      ≤ ∫⁻ x, ∫⁻ y, ∑ k ∈ K, ∑' z, (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x *
          (hcell d n (z + k)).indicator (1 : Vec d → ℝ≥0∞) y ∂τ ∂τ :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∑ k ∈ K, ∑' z, τ (hcell d n z) * τ (hcell d n (z + k)) := by
        have hin : ∀ x : Vec d, ∫⁻ y, ∑ k ∈ K, ∑' z, (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x *
            (hcell d n (z + k)).indicator (1 : Vec d → ℝ≥0∞) y ∂τ =
            ∑ k ∈ K, ∑' z, (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x * τ (hcell d n (z + k)) := fun x => by
          rw [lintegral_sum_tsum τ K (fun k z y => (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x *
            (hcell d n (z + k)).indicator (1 : Vec d → ℝ≥0∞) y) fun k z =>
              (measurable_const.mul (hm (z + k)))]
          refine Finset.sum_congr rfl fun k _ => tsum_congr fun z => ?_
          rw [lintegral_const_mul _ (hm (z + k))]
          rw [lintegral_indicator_one (measurableSet_hcell n _)]
        simp_rw [hin]
        rw [lintegral_sum_tsum τ K (fun k z x => (hcell d n z).indicator (1 : Vec d → ℝ≥0∞) x *
          τ (hcell d n (z + k))) fun k z => (hm z).mul_const _]
        refine Finset.sum_congr rfl fun k _ => tsum_congr fun z => ?_
        rw [lintegral_mul_const _ (hm z), lintegral_indicator_one (measurableSet_hcell n _)]
    _ ≤ ∑ k ∈ K, ∑' z, τ (hcell d n z) ^ 2 :=
        Finset.sum_le_sum fun k _ => tsum_mul_shift_le (fun z => τ (hcell d n z)) k
    _ = 3 ^ d * ∑' z, τ (hcell d n z) ^ 2 := by
        rw [Finset.sum_const, hcard]; simp

/-- The energy of a finite measure is bounded by the squares of its cell masses. -/
theorem energy_le (τ : Measure (Vec d)) [IsFiniteMeasure τ] (α : ℝ) (hα : 0 < α) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂τ ∂τ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * τ Set.univ ^ 2 +
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) *
          (3 ^ d * ∑' z, τ (hcell d n z) ^ 2) := by
  set c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) with hc
  have hS : ∀ n, MeasurableSet (shell d n) := fun n => (isClosed_shell d n).measurableSet
  have hmeas : ∀ n, Measurable fun p : Vec d × Vec d =>
      (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) p := fun n => measurable_one.indicator (hS n)
  have hin : ∀ x : Vec d, ∫⁻ y, (ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) +
      ∑' n, c n * (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y)) ∂τ =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * τ Set.univ +
        ∑' n, c n * ∫⁻ y, (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ∂τ := fun x => by
    have hm : ∀ n, Measurable fun y : Vec d =>
        c n * (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) := fun n =>
      measurable_const.mul ((hmeas n).comp measurable_prodMk_left)
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum fun n => (hm n).aemeasurable]
    congr 1
    exact tsum_congr fun n => lintegral_const_mul _ ((hmeas n).comp measurable_prodMk_left)
  have hmx : ∀ n, Measurable fun x : Vec d =>
      ∫⁻ y, (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ∂τ := fun n =>
    (hmeas n).lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂τ ∂τ
      ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) +
          ∑' n, c n * (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y)) ∂τ ∂τ :=
        lintegral_mono fun x => lintegral_mono fun y => kernel_le α hα x y
    _ = ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * τ Set.univ * τ Set.univ +
        ∑' n, c n * ∫⁻ x, ∫⁻ y, (shell d n).indicator (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ∂τ ∂τ := by
        simp_rw [hin]
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_tsum (f := fun n x => c n * ∫⁻ y, (shell d n).indicator
            (1 : Vec d × Vec d → ℝ≥0∞) (x, y) ∂τ) fun n => (measurable_const.mul (hmx n)).aemeasurable]
        congr 1
        exact tsum_congr fun n => lintegral_const_mul _ (hmx n)
    _ ≤ _ := by
        rw [sq, mul_assoc]
        gcongr with n
        exact lintegral_shell_le τ n

end IntermittentField.Dimension
