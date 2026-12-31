module

public import IntermittentField.Inviscid.Coarse.ShellSum
public import IntermittentField.Inviscid.Bridge.Diffusivity
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The upper bound `(e.inv.upper)`

*The intermittent field* (`sections/07-inviscid.tex`, proof of Lemma 7.2): for `n ≤ 0` and a cell
`Q = x + □_n`, the size `H` of `a_0 - a_n` on `Q`, divided by `σ̄_n(ν)`, has `L^q` norm at most
`C √q`, uniformly in `ν`, `n`, `x` and `q ≥ 1`. The proof bounds `H` by the rescaled shell sizes
`M_i(Q)` of AZ `(e.root.shell)` for `n < i ≤ 0` (each with `L^q` norm `≲ √q`), and sums the
geometric series `∑ 3^{n-i+γ(i-n)}` using `σ̄_n(ν) ≥ ½ 3^{γ n} √(c_*/γ)`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Homogeneity of the `L^q` seminorm for nonnegative extended-real functions. -/
private theorem ivcoarse_eLpNorm_const_mul_enn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ≥0∞)
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ c * X ω) (ENNReal.ofReal q) μ = c * eLpNorm X (ENNReal.ofReal q) μ := by
  have hp0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hpt : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
      (show Measurable (fun ω ↦ c * X ω) from measurable_const.mul hX).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hX.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]
  have h1 : ∀ ω, (c * X ω) ^ q = c ^ q * X ω ^ q := fun ω ↦
    ENNReal.mul_rpow_of_nonneg _ _ hq.le
  simp_rw [h1]
  rw [lintegral_const_mul _ (hX.pow_const q), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Minkowski for a finite nonnegative combination of measurable extended-real functions. -/
private theorem ivcoarse_eLpNorm_sum_const_mul_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (c : ι → ℝ≥0∞) {X : ι → Ω → ℝ≥0∞} (hX : ∀ i, Measurable (X i)) {q : ℝ}
    (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, c i * X i ω) (ENNReal.ofReal q) μ ≤
      ∑ i ∈ s, c i * eLpNorm (X i) (ENNReal.ofReal q) μ := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using hq
  have := eLpNorm_sum_le (μ := μ) (s := s) (f := fun i ω ↦ c i * X i ω) h1
  have e : (∑ i ∈ s, fun ω ↦ c i * X i ω) = fun ω ↦ ∑ i ∈ s, c i * X i ω := by
    funext ω; simp [Finset.sum_apply]
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  · exact Finset.sum_congr rfl fun i _ ↦ ivcoarse_eLpNorm_const_mul_enn μ (c i) (hX i) (by linarith)


/-- A geometric sum indexed by the integer interval `(n, 0]`. -/
private theorem ivcoarse_geom_Ioc_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℤ) :
    ∑ i ∈ Finset.Ioc n 0, r ^ (i - n).toNat ≤ 1 / (1 - r) := by
  have hre : ∑ i ∈ Finset.Ioc n 0, r ^ (i - n).toNat =
      ∑ k ∈ Finset.range (-n).toNat, r ^ (k + 1) := by
    refine Finset.sum_nbij' (fun i ↦ (i - n - 1).toNat) (fun k ↦ n + 1 + (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      simp only [Finset.mem_range]
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Ioc]
      omega
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      omega
    · intro k hk
      omega
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      congr 1
      omega
  rw [hre]
  calc ∑ k ∈ Finset.range (-n).toNat, r ^ (k + 1)
      ≤ ∑' k : ℕ, r ^ (k + 1) :=
        Summable.sum_le_tsum _ (fun k _ ↦ by positivity)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left r |>.congr fun k ↦ by ring)
    _ = r / (1 - r) := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1]
        field_simp
    _ ≤ 1 / (1 - r) := by
        gcongr


/-- Each term of the shell sum is dominated by a fixed geometric term, once `γ ≤ 1/4`. -/
private theorem ivcoarse_shell_term_le {γ : ℝ} (hγ : γ ≤ 1 / 4) {n i : ℤ} (hi : n < i) :
    (3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ)) * (3 : ℝ) ^ (-(γ * (n : ℝ))) ≤
      ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (i - n).toNat := by
  have hk : (((i - n).toNat : ℕ) : ℝ) = (i : ℝ) - n := by
    have : (((i - n).toNat : ℕ) : ℤ) = i - n := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hin : (n : ℝ) + 1 ≤ i := by exact_mod_cast hi
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [hk]
  push_cast
  nlinarith


/-- The constants: the geometric sum of the rescaled shell weights, against the lower bound on
the running diffusivity. -/
private theorem ivcoarse_const_sum_le {γ σ Λ Λ0 E : ℝ} (hγ : γ ≤ 1 / 4) (n : ℤ) (hΛ : 0 < Λ)
    (hlow : 1 / 2 * (3 : ℝ) ^ (γ * (n : ℝ)) * Λ ≤ σ) (hΛ0 : Λ⁻¹ ≤ Λ0) (hE : 0 ≤ E) :
    ∑ i ∈ Finset.Ioc n 0, σ⁻¹ * (2 * (3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ))) * E ≤
      4 * Λ0 * (1 / (1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))) * E := by
  set r : ℝ := (3 : ℝ) ^ (-(3 / 4 : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (γ * (n : ℝ)) := by positivity
  have hσinv : σ⁻¹ ≤ 2 * (3 : ℝ) ^ (-(γ * (n : ℝ))) * Λ0 := by
    have h1 : σ⁻¹ ≤ (1 / 2 * (3 : ℝ) ^ (γ * (n : ℝ)) * Λ)⁻¹ :=
      inv_anti₀ (by positivity) hlow
    refine h1.trans ?_
    rw [Real.rpow_neg (by norm_num), mul_inv, mul_inv, one_div, inv_inv]
    have : 0 ≤ ((3 : ℝ) ^ (γ * (n : ℝ)))⁻¹ := by positivity
    calc 2 * ((3 : ℝ) ^ (γ * (n : ℝ)))⁻¹ * Λ⁻¹ ≤ 2 * ((3 : ℝ) ^ (γ * (n : ℝ)))⁻¹ * Λ0 := by
          gcongr
      _ = _ := by ring
  have hterm : ∀ i ∈ Finset.Ioc n 0, σ⁻¹ * (2 * (3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ))) * E ≤
      4 * Λ0 * E * r ^ (i - n).toNat := by
    intro i hi
    have hni : n < i := (Finset.mem_Ioc.1 hi).1
    have hT := ivcoarse_shell_term_le hγ hni
    have hΛ0' : 0 ≤ Λ0 := le_trans (by positivity) hΛ0
    calc σ⁻¹ * (2 * (3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ))) * E
        ≤ (2 * (3 : ℝ) ^ (-(γ * (n : ℝ))) * Λ0) * (2 * (3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ))) * E := by
          gcongr
      _ = 4 * Λ0 * E * ((3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ)) * (3 : ℝ) ^ (-(γ * (n : ℝ)))) := by
          ring
      _ ≤ 4 * Λ0 * E * r ^ (i - n).toNat := by
          gcongr
  calc _ ≤ ∑ i ∈ Finset.Ioc n 0, 4 * Λ0 * E * r ^ (i - n).toNat := Finset.sum_le_sum hterm
    _ = 4 * Λ0 * E * ∑ i ∈ Finset.Ioc n 0, r ^ (i - n).toNat := by rw [Finset.mul_sum]
    _ ≤ 4 * Λ0 * E * (1 / (1 - r)) := by
        have hΛ0' : 0 ≤ Λ0 := le_trans (by positivity) hΛ0
        gcongr
        exact ivcoarse_geom_Ioc_le hr0 hr1 n
    _ = _ := by ring


/-- **(e.inv.upper)**, with a measurable majorant (`07:116-126`, Lemma 7.1's companion estimate):
for every cell `x + □_n`, `n ≤ 0`, the oscillation size of `a_0 - a_n` on the cell, normalised by
`σ̄_n(ν)`, is bounded by a measurable function `g` of the shells, independent of the exponent, with
`‖g‖_{L^q} ≤ C √q` uniformly in the viscosity, the cell and `q ≥ 1`. The `L^q` norm is written
`(∫⁻ g^q)^{1/q}`. -/
theorem ivcoarse_upper_majorant (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (ν : {v : ℝ // 0 < v}) (n : ℤ), n ≤ 0 → ∀ (x : Vec d),
        ∃ g : (ℤ → ShellField d) → ℝ≥0∞, Measurable g ∧
          (∀ ω, skewSize (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) n (cube x n)
            (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≤ g ω) ∧
          ∀ q : ℝ, 1 ≤ q → (∫⁻ ω, g ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨γB, hγB, hB⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  obtain ⟨C0, hC0, hshell⟩ := Root.eLpNorm_shellSize_le
  set γA : ℝ := min γB (1 / 4) with hγA
  have hγA0 : 0 < γA := lt_min hγB (by norm_num)
  set Λ0 : ℝ := Real.sqrt (γA / cstar) with hΛ0
  set B : ℝ := 1 / (1 - (3 : ℝ) ^ (-(3 / 4 : ℝ))) with hBdef
  have hr1 : (3 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hB0 : 0 < B := by
    have : 0 < 1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
    positivity
  have hΛ00 : 0 < Λ0 := Real.sqrt_pos.2 (by positivity)
  refine ⟨4 * Λ0 * B * (2 * C0), γA, by positivity, hγA0, ?_⟩
  intro γ hγ hγle M hM ν n hn x
  have hγB' : γ ≤ γB := hγle.trans (min_le_left _ _)
  have hγ4 : γ ≤ 1 / 4 := hγle.trans (min_le_right _ _)
  have hMγ : M.gamma = γ := hM.1
  obtain ⟨s₀, -, hall⟩ := hB γ hγ hγB' M hM
  set σ : ℝ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n with hσdef
  have hlow : 1 / 2 * (3 : ℝ) ^ (γ * (n : ℝ)) * Real.sqrt (cstar / γ) ≤ σ := by
    obtain ⟨heq, -, -, -, -⟩ := hall n ν
    set ν' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-γ * (n : ℝ)) * ν.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ν.2⟩ with hν'
    obtain ⟨-, -, -, h0, -⟩ := hall 0 ν'
    beta_reduce at heq h0
    calc 1 / 2 * (3 : ℝ) ^ (γ * (n : ℝ)) * Real.sqrt (cstar / γ)
        = (3 : ℝ) ^ (γ * (n : ℝ)) * (1 / 2 * Real.sqrt (cstar / γ)) := by ring
      _ ≤ (3 : ℝ) ^ (γ * (n : ℝ)) * sigmaBar { M with nu := ν'.1, nu_pos := ν'.2 } 0 :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = σ := heq.symm
  have hΛ : 0 < Real.sqrt (cstar / γ) := Real.sqrt_pos.2 (by positivity)
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hlow
  have hΛinv : (Real.sqrt (cstar / γ))⁻¹ ≤ Λ0 := by
    rw [← Real.sqrt_inv, inv_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hγle hc.le)
  set U : Set (Vec d) := cube x n with hUdef
  have hU : MeasurableSet U := (cube_isDomain x n).1.measurableSet
  have hn1 : ∀ i ∈ Finset.Ioc n 0, n < i := fun i hi ↦ (Finset.mem_Ioc.1 hi).1
  set P := M.P.toMeasure with hP
  set X : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun i ω ↦ Root.shellSize γ i U (ω i) with hX
  have hXm : ∀ i, Measurable (X i) := fun i ↦
    (Root.measurable_shellSize γ i U).comp (measurable_pi_apply i)
  set c : ℤ → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (σ⁻¹ * (2 * (3 : ℝ) ^ (n - i) * (3 : ℝ) ^ (γ * (i : ℝ)))) with hc'
  set g : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∑ i ∈ Finset.Ioc n 0, c i * X i ω with hg
  have hpt : ∀ ω, skewSize σ n U (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≤ g ω := by
    intro ω
    rcases ivcoarse_diff_cases ν.1 n hn ω with ⟨-, h⟩ | ⟨-, h⟩
    · rw [funext h]
      exact ivcoarse_skewSize_le_shells γ σ hσ n U hU ω hn1
    · rw [funext h, ivcoarse_skewSize_zero]
      exact zero_le
  have hgm : Measurable g := Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hXm i)
  refine ⟨g, hgm, hpt, ?_⟩
  intro q hq
  have hq0 : 0 < q := by linarith
  have hs : ∀ i ∈ Finset.Ioc n 0, eLpNorm (X i) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C0 * (Real.sqrt q + Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ))))) := by
    intro i hi
    have hsub : U ⊆ ⋃ j : Fin 1, closure (cube ((fun _ : Fin 1 ↦ x) j) i) := fun y hy ↦
      Set.mem_iUnion.2 ⟨0, subset_closure (compare_cube_mono x (hn1 i hi).le hy)⟩
    have := hshell d M i U 1 (fun _ ↦ x) hsub q hq
    rw [hMγ] at this
    exact this
  have hE : Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ))) ≤ Real.sqrt q := by
    refine Real.sqrt_le_sqrt ?_
    have h2 : Real.log (1 + ((1 : ℕ) : ℝ)) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      norm_num at this ⊢
      exact this
    linarith
  have hEq : 0 ≤ C0 * (Real.sqrt q + Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ)))) := by positivity
  calc (∫⁻ ω, g ω ^ q ∂P) ^ (1 / q) = eLpNorm g (ENNReal.ofReal q) P := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
          hgm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
        simp only [enorm_eq_self]
    _ ≤ ∑ i ∈ Finset.Ioc n 0, c i * eLpNorm (X i) (ENNReal.ofReal q) P :=
        ivcoarse_eLpNorm_sum_const_mul_le P _ c hXm hq
    _ ≤ ∑ i ∈ Finset.Ioc n 0, c i * ENNReal.ofReal (C0 * (Real.sqrt q +
          Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ))))) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul' le_rfl (hs i hi)
    _ = ENNReal.ofReal (∑ i ∈ Finset.Ioc n 0, σ⁻¹ * (2 * (3 : ℝ) ^ (n - i) *
          (3 : ℝ) ^ (γ * (i : ℝ))) * (C0 * (Real.sqrt q +
          Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ)))))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by positivity) hEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4 * Λ0 * B * (C0 * (Real.sqrt q +
          Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ)))))) :=
        ENNReal.ofReal_le_ofReal (ivcoarse_const_sum_le hγ4 n hΛ hlow hΛinv hEq)
    _ ≤ ENNReal.ofReal (4 * Λ0 * B * (2 * C0) * Real.sqrt q) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : 1 ≤ Real.sqrt q := by rw [Real.one_le_sqrt]; exact hq
        have : 0 ≤ 4 * Λ0 * B := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (show Real.sqrt q + Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ))) ≤ 2 * Real.sqrt q by linarith) (le_trans zero_le_one hC0), this]


end IntermittentField
