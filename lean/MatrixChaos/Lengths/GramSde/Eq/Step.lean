module

public import MatrixChaos.Brownian.Api.Basic
public import MatrixChaos.Common.Euler.L2.Energy
public import MatrixChaos.Lengths.GramSde.Eq.Orth
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Block
public import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.SmallTime
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Frozen.leftBrownian_spec

/-! # One step of the Gram matrix of the left Brownian motion

`sections/06-pf-brownian.tex:47`. Restarted at `s`, the step `U = 𝐇^{(s)}_δ` of the left Brownian
motion and the increment `ΔG = G_{s+δ} - G_s` satisfy `UᵗU - e^{κδ} - β(ΔG + ΔGᵗ) = O(δ)` in `L²`,
with `κ = β² c(𝖢)`: this is the discrete form of `d(𝐇ᵗ𝐇) = β 𝐇ᵗ(d𝐆 + d𝐆ᵗ)𝐇 + β² c 𝐇ᵗ𝐇 dt`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem gram_frobNorm_transpose (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm Mᵀ = frobNorm M := by
  apply (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
  simp only [frobNorm_sq_eq_sum_entries, transpose_apply]
  exact Finset.sum_comm

/-- The pointwise bound of the second-order remainder. -/
theorem gram_frobNorm_remainder_le (V ρ : Matrix (Fin d) (Fin d) ℝ) (e : ℝ) :
    frobNorm (Vᵀ * V + ρ + ρᵀ + e • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      frobNorm V ^ 2 + 2 * frobNorm ρ + |e| * Real.sqrt d := by
  have h1 := frobNorm_mul_le Vᵀ V
  rw [gram_frobNorm_transpose] at h1
  have h2 := frobNorm_smul_eq e (1 : Matrix (Fin d) (Fin d) ℝ)
  rw [frobNorm_one_eq] at h2
  have h3 := frobNorm_add_le (Vᵀ * V + ρ + ρᵀ) (e • (1 : Matrix (Fin d) (Fin d) ℝ))
  have h4 := frobNorm_add_le (Vᵀ * V + ρ) ρᵀ
  have h5 := frobNorm_add_le (Vᵀ * V) ρ
  rw [gram_frobNorm_transpose] at h4
  nlinarith [h1, h2, h3, h4, h5]


/-- `e^{κδ} - 1 ≤ κ e^{κT} δ` for `0 ≤ δ ≤ T` and `0 ≤ κ`. -/
theorem gram_exp_sub_one_le {κ δ T : ℝ} (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ T) :
    Real.exp (κ * δ) - 1 ≤ κ * Real.exp (κ * T) * δ := by
  have hκd : 0 ≤ κ * δ := mul_nonneg hκ hδ0
  have h1 : (1 - κ * δ) * Real.exp (κ * δ) ≤ 1 := by
    have h := Real.add_one_le_exp (-(κ * δ))
    rw [Real.exp_neg] at h
    have := mul_le_mul_of_nonneg_right (show 1 - κ * δ ≤ (Real.exp (κ * δ))⁻¹ by linarith)
      (Real.exp_pos (κ * δ)).le
    rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
  have h2 : Real.exp (κ * δ) ≤ Real.exp (κ * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hδ hκ)
  nlinarith [mul_le_mul_of_nonneg_left h2 hκd]

/-- The step of the Gram matrix: with `U` the left Brownian motion of the Brownian motion restarted
at `s`, at time `δ ≤ T`, and `B = β (G_{s+δ} - G_s)`, the quantity `UᵗU - e^{κδ} - (B + Bᵗ)` has
energy `O(δ²)` and `B` has energy `O(δ)`, uniformly in `s`. -/
theorem gram_step_energy (β : ℝ) (hκ : 0 ≤ tensorC σS2 σΩ2 * β ^ 2) (hG : IsSlBrownian P G σS2 σΩ2) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ≥0, δ ≤ T →
      (∀ i j, MemLp (fun ω => ((leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω -
          Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (β • (G (s + δ) ω - G s ω) + (β • (G (s + δ) ω - G s ω))ᵀ)) i j) 2 P) ∧
      energy P (fun ω => (leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω -
          Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (β • (G (s + δ) ω - G s ω) + (β • (G (s + δ) ω - G s ω))ᵀ)) ≤ C * (δ : ℝ) ^ 2 ∧
      (∀ i j, MemLp (fun ω => (β • (G (s + δ) ω - G s ω)) i j) 2 P) ∧
      energy P (fun ω => β • (G (s + δ) ω - G s ω)) ≤ C * δ := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  set κ : ℝ := tensorC σS2 σΩ2 * β ^ 2 with hκdef
  set C₀ : ℝ := β ^ 2 * ⨆ (i) (j) (k) (l), |isoTensor d σS2 σΩ2 i j k l| with hC₀
  obtain ⟨C₄, hC₄, H4⟩ := IsEulerDriver.integral_frobNorm_rpow_limit_sub_one_le (Ω := Ω) (d := d) 4 (by norm_num) C₀ T
  obtain ⟨C₂, hC₂, H2⟩ := IsEulerDriver.integral_frobNorm_sq_limit_sub_one_sub_le (Ω := Ω) (d := d) C₀ T
  set K : ℝ := κ * Real.exp (κ * T) with hK
  refine ⟨3 * (C₄ + 4 * C₂ + d * K ^ 2) + varianceRate d C₀, ?_, ?_⟩
  · have := varianceRate_nonneg (d := d) (C₀ := C₀)
    positivity
  intro s δ hδ
  have hD := (hG.shift s).isEulerDriver β δ
  have hL : TendstoInL2 P (fun n : ℕ => eulerProd (fun u ω => β • (G (s + u) ω - G s ω))
      (uniformPartition δ (2 ^ n))) atTop (leftBrownian (hG.shift s) β δ) := by
    simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec (hG.shift s) β δ).1
  obtain ⟨hi4, hI4⟩ := H4 hδ hD hL
  obtain ⟨hi2, hI2⟩ := H2 hδ hD hL
  have hPD : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hSC : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  set L := leftBrownian (hG.shift s) β δ with hLdef
  have hLm : Measurable L := L.stronglyMeasurable.measurable
  set B : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => β • (G (s + δ) ω - G s ω) with hBdef
  have hBm : Measurable B := ((hG.measurable _).sub (hG.measurable s)).const_smul β
  set e : ℝ := Real.exp (κ * δ) with he
  let X : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => (L ω)ᵀ * L ω - e • (1 : Matrix (Fin d) (Fin d) ℝ) -
    (B ω + (B ω)ᵀ)
  have hXm : Measurable X :=
    ((gram_measurable_mul (htr.comp hLm) hLm).sub measurable_const).sub (hBm.add (htr.comp hBm))
  have hid (ω : Ω) : X ω = (L ω - 1)ᵀ * (L ω - 1) + (L ω - 1 - B ω) + (L ω - 1 - B ω)ᵀ +
      (1 - e) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [X, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, sub_smul, one_smul]
    abel
  have hδ' : (δ : ℝ) ≤ T := NNReal.coe_le_coe.2 hδ
  have hκd : 0 ≤ κ * δ := mul_nonneg hκ δ.coe_nonneg
  have h1e : |1 - e| ≤ K * δ := by
    rw [abs_of_nonpos (by linarith [Real.one_le_exp hκd]), neg_sub]
    exact gram_exp_sub_one_le hκ δ.coe_nonneg hδ'
  have hrem (ω : Ω) : frobNorm (X ω) ^ 2 ≤ 3 * (frobNorm (L ω - 1) ^ 4 +
      4 * frobNorm (L ω - 1 - B ω) ^ 2 + (K * δ) ^ 2 * d) := by
    have h := gram_frobNorm_remainder_le (L ω - 1) (L ω - 1 - B ω) (1 - e)
    rw [← hid ω] at h
    have hd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hc : |1 - e| * Real.sqrt d ≤ K * δ * Real.sqrt d := mul_le_mul_of_nonneg_right h1e hd0
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    set a := frobNorm (L ω - 1) ^ 2 with ha
    set b := frobNorm (L ω - 1 - B ω) with hb
    set c := K * δ * Real.sqrt d with hcdef
    have hX0 := frobNorm_nonneg (X ω)
    have hy : frobNorm (X ω) ≤ a + 2 * b + c := by linarith
    have hsq' : frobNorm (X ω) ^ 2 ≤ (a + 2 * b + c) ^ 2 := pow_le_pow_left₀ hX0 hy 2
    have : (a + 2 * b + c) ^ 2 ≤ 3 * (a ^ 2 + 4 * b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a - c), sq_nonneg (2 * b - c)]
    have hc2 : c ^ 2 = (K * δ) ^ 2 * d := by rw [hcdef, mul_pow, hsq]
    have ha2 : a ^ 2 = frobNorm (L ω - 1) ^ 4 := by rw [ha]; ring
    linarith
  have hi4' : Integrable (fun ω => frobNorm (L ω - 1) ^ 4) P := by
    simpa only [Real.rpow_ofNat] using hi4
  have hI4' : ∫ ω, frobNorm (L ω - 1) ^ 4 ∂P ≤ C₄ * (δ : ℝ) ^ 2 := by
    have h := hI4
    simp only [Real.rpow_ofNat] at h
    rwa [show ((4 : ℝ) / 2) = 2 by norm_num, Real.rpow_two] at h
  have hI2' : ∫ ω, frobNorm (L ω - 1 - B ω) ^ 2 ∂P ≤ C₂ * (δ : ℝ) ^ 2 := by
    exact hI2
  have hi2' : Integrable (fun ω => frobNorm (L ω - 1 - B ω) ^ 2) P := hi2
  have hg : Integrable (fun ω => 3 * (frobNorm (L ω - 1) ^ 4 +
      4 * frobNorm (L ω - 1 - B ω) ^ 2 + (K * δ) ^ 2 * d)) P :=
    ((hi4'.add (hi2'.const_mul 4)).add (integrable_const _)).const_mul 3
  have hiX : Integrable (fun ω => frobNorm (X ω) ^ 2) P :=
    hg.mono' ((gram_measurable_frobNorm.comp hXm).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hrem ω)
  refine ⟨gram_memLp_entries hXm hiX, ?_, ?_, ?_⟩
  · calc energy P X ≤ ∫ ω, 3 * (frobNorm (L ω - 1) ^ 4 + 4 * frobNorm (L ω - 1 - B ω) ^ 2 +
          (K * δ) ^ 2 * d) ∂P := integral_mono hiX hg hrem
      _ = 3 * (∫ ω, frobNorm (L ω - 1) ^ 4 ∂P + 4 * ∫ ω, frobNorm (L ω - 1 - B ω) ^ 2 ∂P +
          (K * δ) ^ 2 * d) := by
        rw [integral_const_mul, integral_add (f := fun ω => frobNorm (L ω - 1) ^ 4 +
          4 * frobNorm (L ω - 1 - B ω) ^ 2) (g := fun _ => (K * δ) ^ 2 * d)
          (hi4'.add (hi2'.const_mul 4)) (integrable_const _),
          integral_add (f := fun ω => frobNorm (L ω - 1) ^ 4)
          (g := fun ω => 4 * frobNorm (L ω - 1 - B ω) ^ 2) hi4' (hi2'.const_mul 4),
          integral_const_mul]
        simp
      _ ≤ _ := by
        have hK2 : 0 ≤ K ^ 2 * d := by positivity
        nlinarith [mul_nonneg hK2 (sq_nonneg (δ : ℝ)), hI4', hI2',
          mul_nonneg (varianceRate_nonneg (d := d) (C₀ := C₀)) (sq_nonneg (δ : ℝ))]
  · intro i j
    have h := hD.memLp_increment (zero_le : (0 : ℝ≥0) ≤ δ) le_rfl i j (p := 2) ENNReal.ofNat_ne_top
    simpa using h
  · have h := energy_increment_le hD (zero_le : (0 : ℝ≥0) ≤ δ) le_rfl
    have h0 : (fun ω => β • (G (s + δ) ω - G s ω) - β • (G (s + 0) ω - G s ω)) =
        fun ω => β • (G (s + δ) ω - G s ω) := by simp
    simp only [h0] at h
    calc _ ≤ _ := h
      _ ≤ _ := by
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [mul_nonneg (show 0 ≤ 3 * (C₄ + 4 * C₂ + d * K ^ 2) by positivity) δ.coe_nonneg,
          varianceRate_nonneg (d := d) (C₀ := C₀)]

end MatrixChaos
