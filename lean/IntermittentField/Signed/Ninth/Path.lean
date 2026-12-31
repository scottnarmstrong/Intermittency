module

public import IntermittentField.Signed.Ninth.Face
public import IntermittentField.Signed.Ninth.Field
public import IntermittentField.Signed.Ninth.Comb
public import IntermittentField.Signed.Dual.Compare
public import IntermittentField.Inviscid.Negative.Path.Sub
import IntermittentField.Inviscid.Balance.Flux.Pairing
import IntermittentField.Inviscid.Cells.Mean

/-!
# Step 1 of the proof of Remark 3.3: the pathwise Cauchy bound for `𝟙_{A_*} J^ν_0 e eᵀ`

`sections/07-inviscid.tex:291-294`. On the regularity event, for `0 < s < 1`, `a < 2s`, `n ≤ -2`,
`‖𝟙_{A_*}(F^ν - F^μ)‖_{H^{-s}} ≤ K (3^{(s-a/2)n}(ρ_ν + ρ_μ) + 3^{-n} Σ_k δ_k)`, where `ρ_ν = K_{a,ν}^{1/2} R_ν` and
`δ_k` bounds `‖u^ν[e_k] - u⁰[e_k]‖_∞ + ‖u^μ[e_k] - u⁰[e_k]‖_∞`. The three terms are `𝟙_{A_*}(F - P_nF)` for `ν` and
`μ` (`cnlim_negative_col`) and `𝟙_{A_*}P_n(F^ν - F^μ)` (`cnlim_face`, bounded in `H^{-s}` by its sup norm,
`cnlim_hasSobolevNormLE_bdd`); the matrix field of `cnlim_L` has the entries `e_j Σ_k e_k 𝟙_{A_*}∂_i u^ν_0[e_k]` and
the transfer to the dual norm is `sgdual_le_of_hasSobolevNormLE`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- The projection difference, restricted to `A_*`, is measurable. -/
private theorem cnlim_measurable_proj [NeZero d] (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (k i : Fin d)
    {n : ℤ} (hn : n ≤ 0) :
    Measurable ((cube (0 : Vec d) (-2)).indicator fun x ↦
      ivcoarse_projection n (cnlim_col ν ω k) x i - ivcoarse_projection n (cnlim_col μ ω k) x i) := by
  have hA := (cube_isDomain (0 : Vec d) (-2)).1.measurableSet
  have h : Measurable fun x ↦ (ivneg_avg n (fun y ↦ ((cnlim_col ν ω k y i : ℝ) : ℂ)) x).re -
      (ivneg_avg n (fun y ↦ ((cnlim_col μ ω k y i : ℝ) : ℂ)) x).re :=
    (Complex.measurable_re.comp (ivneg_measurable_avg n _)).sub
      (Complex.measurable_re.comp (ivneg_measurable_avg n _))
  have key : ((cube (0 : Vec d) (-2)).indicator fun x ↦
      ivcoarse_projection n (cnlim_col ν ω k) x i - ivcoarse_projection n (cnlim_col μ ω k) x i) =
      (cube (0 : Vec d) (-2)).indicator fun x ↦ (ivneg_avg n (fun y ↦ ((cnlim_col ν ω k y i : ℝ) : ℂ)) x).re -
        (ivneg_avg n (fun y ↦ ((cnlim_col μ ω k y i : ℝ) : ℂ)) x).re := by
    funext x
    by_cases hx : x ∈ cube (0 : Vec d) (-2)
    · have hxD := ivcells_cube_two_subset hx
      simp only [Set.indicator_of_mem hx]
      rw [ivneg_avg_ofReal hn (fun y ↦ cnlim_col ν ω k y i) hxD,
        ivneg_avg_ofReal hn (fun y ↦ cnlim_col μ ω k y i) hxD, Complex.ofReal_re, Complex.ofReal_re]
      rfl
    · simp [Set.indicator_of_notMem hx]
  rw [key]
  exact h.indicator hA

/-- **One column** (07:291-293): `‖𝟙_{A_*} ∂_i(u^ν_k - u^μ_k)‖_{H^{-s}} ≤ C X (ρ_ν + ρ_μ) + 2·3^{-n} δ`. -/
theorem cnlim_path_col [NeZero d] (hd : 2 ≤ d) {s a C : ℝ} (hs : 0 < s)
    (hneg : ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (k : Fin d),
      ivcoarse_K M a ν ω ≠ ⊤ → ∀ (i : Fin d) {n : ℤ}, n ≤ -2 →
        HasSobolevNormLE (-s)
          (Set.indicator (cube (0 : Vec d) (-2)) fun x ↦
            cnlim_col ν ω k x i - ivcoarse_projection n (cnlim_col ν ω k) x i)
          (C * (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω) * ((3 : ℝ) ^ n) ^ (s - a / 2)))
    (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hT : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
    (hinv : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
    (ν μ : {v : ℝ // 0 < v}) (hKν : ivcoarse_K M a ν ω ≠ ⊤) (hKμ : ivcoarse_K M a μ ω ≠ ⊤)
    (k i : Fin d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ivcells_dist 0 (Pi.single k 1) ω ν + ivcells_dist 0 (Pi.single k 1) ω μ ≤ ENNReal.ofReal δ)
    {n : ℤ} (hn : n ≤ -2) :
    HasSobolevNormLE (-s)
      (Set.indicator (cube (0 : Vec d) (-2)) fun x ↦ cnlim_col ν ω k x i - cnlim_col μ ω k x i)
      (C * (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω) * ((3 : ℝ) ^ n) ^ (s - a / 2) +
        C * (Real.sqrt (ivcoarse_K M a μ ω).toReal * ivpre_R M μ ω) * ((3 : ℝ) ^ n) ^ (s - a / 2) +
        2 * ((3 : ℝ) ^ n)⁻¹ * δ) := by
  have hn0 : n ≤ 0 := by omega
  have hA := (cube_isDomain (0 : Vec d) (-2)).1.measurableSet
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ := by positivity
  set Q : Vec d → ℝ := (cube (0 : Vec d) (-2)).indicator fun x ↦
    ivcoarse_projection n (cnlim_col ν ω k) x i - ivcoarse_projection n (cnlim_col μ ω k) x i with hQ
  have hQb : HasSobolevNormLE (-s) Q (2 * ((3 : ℝ) ^ n)⁻¹ * δ) := by
    refine cnlim_hasSobolevNormLE_bdd hs.le (by positivity) (cnlim_measurable_proj ν μ ω k i hn0)
      (fun x ↦ ?_) (fun x hx ↦ ?_)
    · by_cases hx : x ∈ cube (0 : Vec d) (-2)
      · have hxD := ivcells_cube_two_subset hx
        have := (cnlim_face hd M hγ hω hT hinv ν μ k i hn0 hxD).trans
          (mul_le_mul' le_rfl hδ)
        rw [← ENNReal.ofReal_mul (by positivity)] at this
        simp only [hQ, Set.indicator_of_mem hx]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
      · simp only [hQ, Set.indicator_of_notMem hx, abs_zero]; positivity
    · simp only [hQ]
      exact Set.indicator_of_notMem (fun h ↦ hx (ivcells_cube_two_subset h)) _
  have h1 := hneg M ν ω k hKν i hn
  have h2 := hneg M μ ω k hKμ i hn
  have h12 := ivneg_hasSobolevNormLE_sub h1 h2
  have h123 := ivreg_hasSobolevNormLE_lin 1 1 h12 hQb
  refine cnlim_hasSobolevNormLE_mono (ivflux_hasSobolevNormLE_congr h123 ?_) (le_of_eq (by simp))
  refine Filter.Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ cube (0 : Vec d) (-2)
  · simp only [hQ, Set.indicator_of_mem hx, Pi.sub_apply]
    ring
  · simp [hQ, Set.indicator_of_notMem hx]

/-- The entries of the difference field are combinations of the column differences. -/
theorem cnlim_entry_le [NeZero d] {s : ℝ} (e : Vec d) (he1 : ∀ k, |e k| ≤ 1) (ν μ : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (b : Fin d → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hcol : ∀ k i, HasSobolevNormLE (-s)
      (Set.indicator (cube (0 : Vec d) (-2)) fun x ↦ cnlim_col ν ω k x i - cnlim_col μ ω k x i) (b k))
    (i j : Fin d) :
    HasSobolevNormLE (-s) (fun y : Vec d ↦
      (cnlim_F e ν ω (WithLp.toLp 2 y) - cnlim_F e μ ω (WithLp.toLp 2 y)) i j) (∑ k, b k) := by
  have hsum := cnlim_hasSobolevNormLE_sum (s := -s) Finset.univ (fun k ↦ e k * e j)
    (fun k ↦ Set.indicator (cube (0 : Vec d) (-2)) fun x ↦ cnlim_col ν ω k x i - cnlim_col μ ω k x i) b
    (fun k _ ↦ hcol k i)
  refine cnlim_hasSobolevNormLE_mono (ivflux_hasSobolevNormLE_congr hsum (Filter.Eventually.of_forall
    fun y ↦ ?_)) (Finset.sum_le_sum fun k _ ↦ ?_)
  · simp only [Matrix.sub_apply, cnlim_F_apply]
    by_cases hy : y ∈ cube (0 : Vec d) (-2)
    · simp only [Set.indicator_of_mem hy]
      rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [Set.indicator_of_notMem hy]
  · calc |e k * e j| * b k ≤ 1 * b k :=
          mul_le_mul_of_nonneg_right (by rw [abs_mul]; nlinarith [abs_nonneg (e k), abs_nonneg (e j), he1 k, he1 j])
            (hb0 k)
      _ = b k := one_mul _

/-- Algebra of the constant: `d Σ_k (c + 2Yδ_k) ≤ (dC+2)(…)`, in abstract form. -/
private theorem cnlim_const_le {d : ℕ} {C X Y ρ σ : ℝ} (δ : Fin d → ℝ) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hδ : ∀ k, 0 ≤ δ k) :
    ∑ k, (C * ρ * X + C * σ * X + 2 * Y * δ k) ≤
      (d * C + 2) * (X * (ρ + σ) + Y * ∑ k, δ k) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h0 : 0 ≤ Y * ∑ k, δ k := mul_nonneg hY (Finset.sum_nonneg fun k _ ↦ hδ k)
  have h1 : 0 ≤ C * X * (ρ + σ) := by positivity
  have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith [mul_nonneg h2 h1, mul_nonneg h2 h0]

/-- **The pathwise Cauchy bound for `𝟙_{A_*} J^ν_0 e eᵀ`** (07:291-294), in the dual norm. -/
theorem cnlim_path [NeZero d] (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ABKModel d) (_ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
      {ω : ℤ → ShellField d} (_ : ω ∈ ivbridge_regEvent M)
      (_ : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
      (_ : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
      (e : Vec d), vecDot e e = 1 → ∀ (ν μ : {v : ℝ // 0 < v}),
      ivcoarse_K M a ν ω ≠ ⊤ → ivcoarse_K M a μ ω ≠ ⊤ → ∀ {δ : Fin d → ℝ}, (∀ k, 0 ≤ δ k) →
      (∀ k, ivcells_dist 0 (Pi.single k 1) ω ν + ivcells_dist 0 (Pi.single k 1) ω μ ≤
        ENNReal.ofReal (δ k)) → ∀ {n : ℤ}, n ≤ -2 →
      MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ≤
        ENNReal.ofReal (K * (((3 : ℝ) ^ n) ^ (s - a / 2) *
          (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω +
            Real.sqrt (ivcoarse_K M a μ ω).toReal * ivpre_R M μ ω) + ((3 : ℝ) ^ n)⁻¹ * ∑ k, δ k)) := by
  obtain ⟨C, hC, hneg⟩ := cnlim_negative_col (d := d) hs hs1 ha
  obtain ⟨K₀, hK₀, hdual⟩ := sgdual_le_of_hasSobolevNormLE d hs.le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨K₀ * d * (d * C + 2), by positivity, fun M hγ ω hω hT hinv e he ν μ hKν hKμ δ hδ0 hδ n hn ↦ ?_⟩
  have he1 : ∀ k, |e k| ≤ 1 := fun k ↦ by
    have : e k * e k ≤ vecDot e e :=
      Finset.single_le_sum (f := fun j ↦ e j * e j) (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
    rw [he] at this
    exact abs_le_one_iff_mul_self_le_one.2 this
  have hR := ivpre_one_le_R M ν ω
  have hR' := ivpre_one_le_R M μ ω
  have hρν0 : 0 ≤ Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hR)
  have hρμ0 : 0 ≤ Real.sqrt (ivcoarse_K M a μ ω).toReal * ivpre_R M μ ω :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hR')
  have hX0 : 0 ≤ ((3 : ℝ) ^ n) ^ (s - a / 2) := by positivity
  have hY0 : 0 ≤ ((3 : ℝ) ^ n)⁻¹ := by positivity
  have hcol := fun k i ↦ cnlim_path_col hd hs (fun M ν ω k hK i n hn ↦ hneg M ν ω k hK i hn) M hγ hω hT hinv
    ν μ hKν hKμ k i (hδ0 k) (hδ k) hn
  generalize Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω = ρ at *
  generalize Real.sqrt (ivcoarse_K M a μ ω).toReal * ivpre_R M μ ω = σ at *
  generalize ((3 : ℝ) ^ n) ^ (s - a / 2) = X at *
  generalize ((3 : ℝ) ^ n)⁻¹ = Y at *
  have hb0 : ∀ k, 0 ≤ C * ρ * X + C * σ * X + 2 * Y * δ k := fun k ↦ by have := hδ0 k; positivity
  have hent := cnlim_entry_le (s := s) e he1 ν μ ω _ hb0 hcol
  have hint : ∀ (ν : {v : ℝ // 0 < v}) (i j : Fin d), Integrable (fun x ↦ cnlim_F e ν ω x i j) := fun ν i j ↦ by
    simpa using cnlim_integrable_F e ν ω i j (Ψ := fun _ ↦ 1) continuous_const
  rw [show (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) = fun Φ ↦ MatrixChaos.funPairing
    (MatrixChaos.testMatrix Φ) (fun x ↦ cnlim_F e ν ω x - cnlim_F e μ ω x) from
    funext fun Φ ↦ cnlim_L_sub e ν μ ω Φ]
  refine (hdual (fun x ↦ cnlim_F e ν ω x - cnlim_F e μ ω x) (fun _ _ ↦ ∑ k, (C * ρ * X + C * σ * X + 2 * Y * δ k))
    (fun i j ↦ (hint ν i j).sub (hint μ i j)) hent).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  generalize hB : ∑ k, (C * ρ * X + C * σ * X + 2 * Y * δ k) = B
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun k _ ↦ hb0 k
  have hsq : Real.sqrt (∑ _i : Fin d, ∑ _j : Fin d, B ^ 2) = d * B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * (d * B ^ 2) = (d * B) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hle := hB ▸ cnlim_const_le (d := d) δ hC hX0 hY0 hρν0 hρμ0 hδ0
  rw [hsq]
  calc K₀ * (d * B) = K₀ * d * B := by ring
    _ ≤ K₀ * d * ((d * C + 2) * (X * (ρ + σ) + Y * ∑ k, δ k)) := by gcongr
    _ = _ := by ring

end IntermittentField
