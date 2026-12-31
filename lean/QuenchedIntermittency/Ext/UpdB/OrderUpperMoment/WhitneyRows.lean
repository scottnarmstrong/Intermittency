module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.ClippedRow
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.WhitneyIndep
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.RowMoment
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The rows of the block Whitney columns

Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). The clipped rows of the columns
`Z_ι + Z^m_ι` and `ε_h Z^h_ι` and of their square roots: they dominate `Ξ_r` and `ε_h Ξ^h_r`, clipped
at one, and their square roots, and have the exponential moments of AZ's clipped columns.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.Separation QuenchedIntermittency.OrderBlock
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

variable {d : ℕ} [NeZero d]

/-- The clipped row of the columns `Z_ι + Z^m_ι`. -/
@[expose] noncomputable def mainRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  clippedRow (1 / 1024) (fun i ↦ (mainColumn M (qibCd d) Lh x i ω).toReal) r

/-- The clipped row of the square roots of the columns `Z_ι + Z^m_ι`. -/
@[expose] noncomputable def mainRootRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  clippedRow (1 / 1024 / 2) (fun i ↦ Real.sqrt (mainColumn M (qibCd d) Lh x i ω).toReal) r

/-- The clipped row of the columns `ε_h Z^h_ι`. -/
@[expose] noncomputable def homRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  clippedRow (1 / 1024) (fun i ↦ (homColumn M (qibCd d) Lh x i ω).toReal) r

/-- The clipped row of the square roots of the columns `ε_h Z^h_ι`. -/
@[expose] noncomputable def homRootRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  clippedRow (1 / 1024 / 2) (fun i ↦ Real.sqrt (homColumn M (qibCd d) Lh x i ω).toReal) r

theorem mainRow_nonneg (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) (ω : ℤ → ShellField d) :
    0 ≤ mainRow M Lh x r ω := clippedRow_nonneg _ (fun _ ↦ ENNReal.toReal_nonneg) _

theorem mainRootRow_nonneg (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) (ω : ℤ → ShellField d) :
    0 ≤ mainRootRow M Lh x r ω := clippedRow_nonneg _ (fun _ ↦ Real.sqrt_nonneg _) _

theorem homRow_nonneg (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) (ω : ℤ → ShellField d) :
    0 ≤ homRow M Lh x r ω := clippedRow_nonneg _ (fun _ ↦ ENNReal.toReal_nonneg) _

theorem homRootRow_nonneg (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) (ω : ℤ → ShellField d) :
    0 ≤ homRootRow M Lh x r ω := clippedRow_nonneg _ (fun _ ↦ Real.sqrt_nonneg _) _

private theorem measurable_clippedRow {Ω : Type*} [MeasurableSpace Ω] (a : ℝ) {y : ℤ → Ω → ℝ}
    (hy : ∀ i, Measurable (y i)) (r : ℤ) : Measurable fun ω ↦ clippedRow a (fun i ↦ y i ω) r :=
  Measurable.tsum fun _ ↦ measurable_const.min ((hy _).const_mul _)

theorem measurable_mainRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) :
    Measurable (mainRow M Lh x r) :=
  measurable_clippedRow _ (fun i ↦ (measurable_mainColumn M qibCd_ge_hundred Lh x i).ennreal_toReal) r

theorem measurable_mainRootRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) :
    Measurable (mainRootRow M Lh x r) :=
  measurable_clippedRow _
    (fun i ↦ (measurable_mainColumn M qibCd_ge_hundred Lh x i).ennreal_toReal.sqrt) r

theorem measurable_homRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) :
    Measurable (homRow M Lh x r) :=
  measurable_clippedRow _ (fun i ↦ (measurable_homColumn M qibCd_ge_hundred Lh x i).ennreal_toReal) r

theorem measurable_homRootRow (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ) :
    Measurable (homRootRow M Lh x r) :=
  measurable_clippedRow _
    (fun i ↦ (measurable_homColumn M qibCd_ge_hundred Lh x i).ennreal_toReal.sqrt) r

/-- The bounds of the rows for columns with the tails of the Whitney columns. -/
private theorem exists_rows_of_tail (C₀ c₁ : ℝ) (hC₀ : 1 ≤ C₀) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 < K → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ ε : ℝ)
        (Z : ℤ → Ω → ℝ≥0∞), 0 < γ → γ ≤ γ₀ → 0 < ε → ε ≤ 1 → (∀ i, Measurable (Z i)) →
        (∀ b : ℤ, iIndepFun (fun i : ℤ ↦ Z (i * 3 + b)) μ) →
        (∀ i, ∃ U V : Ω → ℝ, Measurable U ∧ Measurable V ∧ (∀ ω, 0 ≤ U ω) ∧ (∀ ω, 0 ≤ V ω) ∧
          (∀ ω, (Z i ω).toReal ≤ U ω + V ω) ∧ (∀ᵐ ω ∂μ, Z i ω ≠ ∞) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω / (C₀ * ε * γ))) ∂μ ≤ 2 ∧
          ∀ z : ℝ, 0 ≤ z → μ {ω | z < V ω} ≤
            ENNReal.ofReal (C₀ * Real.exp (-((z * Real.exp (c₁ / γ)) ^ (1 / 4 : ℝ))))) →
        (∀ᵐ ω ∂μ, ∀ r, (∀ t ≤ 1,
            ENNReal.ofReal t < whitneyColumnSum (1 / 1024) (fun i ↦ Z i ω) r →
              t ≤ clippedRow (1 / 1024) (fun i ↦ (Z i ω).toReal) r) ∧
          (whitneyColumnSum (1 / 1024) (fun i ↦ Z i ω) r ≤ 1 →
            Real.sqrt (whitneyColumnSum (1 / 1024) (fun i ↦ Z i ω) r).toReal ≤
              clippedRow (1 / 1024 / 2) (fun i ↦ Real.sqrt (Z i ω).toReal) r)) ∧
        ∀ (lo hi : ℤ) (I : Finset ℤ) (w : ℤ → ℝ) (t : ℝ), lo ≤ hi → I ⊆ Finset.Icc lo hi →
          (∀ r ∈ I, w r ∈ Set.Icc 0 1) → 0 ≤ t → t ≤ K * γ ^ (-(3 / 4) : ℝ) →
          (C * t * γ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r *
              clippedRow (1 / 1024) (fun i ↦ (Z i ω).toReal) r)) ∂μ ≤
            ENNReal.ofReal (Real.exp (C * (t * γ * ∑ r ∈ I, w r +
              (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1)))) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r *
              clippedRow (1 / 1024 / 2) (fun i ↦ Real.sqrt (Z i ω).toReal) r)) ∂μ ≤
            ENNReal.ofReal (Real.exp (C * ((t * Real.sqrt (ε * γ) + t ^ 2 * (ε * γ)) * ∑ r ∈ I, w r +
              (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1))) := by
  obtain ⟨C, hC, h₂⟩ := exists_clippedRow_moment C₀ c₁ hC₀ hc₁
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ K hK
  refine ⟨γ₂, hγ₂, fun {Ω} _ μ _ γ ε Z hγ hγ' hε hε' hZ hind h ↦ ?_⟩
  obtain ⟨hs, hm⟩ := h₂ μ γ ε Z hγ hγ' hε hε' hZ hind fun i ↦ by
    obtain ⟨U, V, hU, hV, hU0, hV0, hle, -, hUV⟩ := h i
    exact ⟨U, V, hU, hV, hU0, hV0, hle, hUV⟩
  refine ⟨?_, hm⟩
  have hfin : ∀ᵐ ω ∂μ, ∀ i, Z i ω ≠ ∞ := ae_all_iff.2 fun i ↦ by
    obtain ⟨U, V, -, -, -, -, -, hf, -⟩ := h i
    exact hf
  filter_upwards [hs, hfin] with ω hω hf r
  exact ⟨fun _ ht h ↦ le_clippedRow ht hf (hω r).1 h, fun h ↦ sqrt_toReal_tsum_le_clippedRow (hω r).2 h⟩

/-- The rows of `Z_ι + Z^m_ι`: the bounds of `Ξ_r` and the exponential moments. The constants do not
depend on `L_h`. -/
theorem exists_mainRow_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 < K → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (Lh : ℤ) (x : Vec d),
        (∀ᵐ ω ∂M.P.toMeasure, ∀ r,
          (∀ t ≤ 1, ENNReal.ofReal t < blockXi M (qibCd d) Lh x ω r → t ≤ mainRow M Lh x r ω) ∧
          (blockXi M (qibCd d) Lh x ω r ≤ 1 →
            Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal ≤ mainRootRow M Lh x r ω)) ∧
        ∀ (lo hi : ℤ) (I : Finset ℤ) (w : ℤ → ℝ) (t : ℝ), lo ≤ hi → I ⊆ Finset.Icc lo hi →
          (∀ r ∈ I, w r ∈ Set.Icc 0 1) → 0 ≤ t → t ≤ K * γ ^ (-(3 / 4) : ℝ) →
          (C * t * γ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r * mainRow M Lh x r ω))
              ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp (C * (t * γ * ∑ r ∈ I, w r +
                (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1)))) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r * mainRootRow M Lh x r ω))
              ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp (C * ((t * Real.sqrt (1 * γ) +
                t ^ 2 * (1 * γ)) * ∑ r ∈ I, w r +
                  (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1))) := by
  obtain ⟨C₀, c₁, γ₁, hC₀, hc₁, hγ₁, h₁⟩ := exists_mainColumn_tail d cstar hcstar (qibCd d)
    qibCd_ge_hundred
  obtain ⟨C, hC, h₂⟩ := exists_rows_of_tail C₀ c₁ hC₀ hc₁
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ K hK
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ M hM hR hγ Lh x ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  exact h₂ M.P.toMeasure γ 1 (mainColumn M (qibCd d) Lh x) hγ0
    (hγ.trans (min_le_right _ _)) one_pos le_rfl (measurable_mainColumn M qibCd_ge_hundred Lh x)
    (iIndepFun_mainColumn M Lh x) fun i ↦ by
      simpa only [mul_one] using h₁ γ M hM hR (hγ.trans (min_le_left _ _)) Lh x i

/-- The rows of `ε Z^h_ι`, for `L_h ≥ C_hom |log ε|`. -/
theorem exists_homRow_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C Chom : ℝ, 1 ≤ C ∧ 8 ≤ Chom ∧ ∀ K : ℝ, 0 < K → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), γ ≤ ε / C → ∀ Lh : ℤ, 0 ≤ Lh → Chom * |Real.log ε| ≤ Lh →
        ∀ x : Vec d,
        (∀ᵐ ω ∂M.P.toMeasure, ∀ r,
          (∀ t ≤ 1, ENNReal.ofReal t < blockXiHom M (qibCd d) Lh x ω r → t ≤ homRow M Lh x r ω) ∧
          (blockXiHom M (qibCd d) Lh x ω r ≤ 1 →
            Real.sqrt (blockXiHom M (qibCd d) Lh x ω r).toReal ≤ homRootRow M Lh x r ω)) ∧
        ∀ (lo hi : ℤ) (I : Finset ℤ) (w : ℤ → ℝ) (t : ℝ), lo ≤ hi → I ⊆ Finset.Icc lo hi →
          (∀ r ∈ I, w r ∈ Set.Icc 0 1) → 0 ≤ t → t ≤ K * γ ^ (-(3 / 4) : ℝ) →
          (C * t * γ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r * homRow M Lh x r ω))
              ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp (C * (t * γ * ∑ r ∈ I, w r +
                (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1)))) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r * homRootRow M Lh x r ω))
              ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp (C * ((t * Real.sqrt (ε * γ) +
                t ^ 2 * (ε * γ)) * ∑ r ∈ I, w r +
                  (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1))) := by
  obtain ⟨C₀, Chom, c₁, γ₁, hC₀, hChom, hc₁, hγ₁, h₁⟩ := exists_homColumn_tail d cstar hcstar
    (qibCd d) qibCd_ge_hundred
  obtain ⟨C, hC, h₂⟩ := exists_rows_of_tail C₀ c₁ hC₀ hc₁
  refine ⟨max C C₀, Chom, hC.trans (le_max_left _ _), hChom, fun K hK ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ K hK
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ M hM hR hγ ε hε hγε Lh hLh hLhε x ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hC0 := zero_lt_one.trans_le hC
  have hC₀0 := zero_lt_one.trans_le hC₀
  have h3 := h₁ γ M hM hR (hγ.trans (min_le_left _ _)) ε hε (hγε.trans
    (div_le_div_of_nonneg_left hε.1.le hC₀0 (le_max_right _ _))) Lh hLhε x
  obtain ⟨hs, hm⟩ := h₂ M.P.toMeasure γ ε (homColumn M (qibCd d) Lh x) hγ0
    (hγ.trans (min_le_right _ _)) hε.1 (hε.2.trans (by norm_num))
    (measurable_homColumn M qibCd_ge_hundred Lh x)
    (iIndepFun_homColumn M hLh x) h3
  refine ⟨hs, fun lo hi I w t hlo hI hw ht htK ↦ ?_⟩
  have hW : 0 ≤ ∑ r ∈ I, w r := Finset.sum_nonneg fun r hr ↦ (hw r hr).1
  have hlen : 0 ≤ (hi : ℝ) - lo + 1 := by
    have : (lo : ℝ) ≤ hi := by exact_mod_cast hlo
    linarith only [this]
  have hε0 := hε.1
  obtain ⟨h4, h5⟩ := hm lo hi I w t hlo hI hw ht htK
  constructor
  · intro hCt
    refine (h4 (le_trans ?_ hCt)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · gcongr
      exact le_max_left _ _
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine h5.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end QuenchedIntermittency.OrderMoment
