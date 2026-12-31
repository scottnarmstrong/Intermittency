module

public import IntermittentField.Zero.Separations.Meas
public import IntermittentField.Corollaries.Separations.Mass
import IntermittentField.Zero.Separations.Lip
import IntermittentField.Genealogy.Descent.Startup

/-! # Comparing two families of cell matrices in Corollary 3.11 (09:6)

`zsepI P Φ ξ m n s U` is the integral of `tendsto_separations` (and of `tendsto_separations_inviscid`) for
the cell matrices `U`. If two families `U₀`, `U₁` of cell matrices are measurable (after a.e. modification)
and their cells of `□_{m-2}` are within `δ(ω)` in operator norm, then
`|zsepI U₀ − zsepI U₁| ≤ K ∫ δ`, where `K` is a Lipschitz constant of `ψ` (`zsep_psi_lipschitz`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

open Classical in
/-- The left side of Corollary 3.11 for the cell matrices `U` (indexed by the cell index). -/
@[expose] def zsepI (P : Measure (ℤ → ShellField d)) (Φ : Fin r → ℝ → ℝ) (ξ : Vec d) (m n : ℤ)
    (s : Fin (r - 1) → ℤ) (U : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d) : ℝ :=
  ∫ ω, ∫ x₁, ∫ G, ∫ Z,
    (if ∀ j, x₁ + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2) then
      ∏ i, Φ i (Real.sqrt 2 * vecNorm (matVecMul (U (cellOf n (x₁ + crsepnOff s G i)) ω) ξ) *
        Z i)
    else 0) ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
      ∂(Measure.pi fun _ : Fin (r - 1) ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 : Measure (Vec d)))
      ∂crsepnUnif d (m - 2) ∂P

/-- `zsepI` is the iterated integral of `zsepF` when the cell matrices agree a.e. with a version `V`. -/
theorem zsepI_eq [NeZero d] (P : Measure (ℤ → ShellField d)) (Φ : Fin r → ℝ → ℝ) (ξ : Vec d)
    (m n : ℤ) (s : Fin (r - 1) → ℤ) (U V : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d)
    (h : ∀ᵐ ω ∂P, ∀ x ∈ cube (0 : Vec d) (m - 2), V (cellOf n x) ω = U (cellOf n x) ω) :
    zsepI P Φ ξ m n s U = ∫ ω, ∫ x₁, ∫ G, zsepF Φ ξ m n s V ω x₁ G
      ∂(Measure.pi fun _ : Fin (r - 1) ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 : Measure (Vec d)))
      ∂crsepnUnif d (m - 2) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  by_cases hc : ∀ j, x₁ + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2)
  · simp only [zsepF, hc, implies_true, ↓reduceIte, crsepnPsi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)
    simp only [hω _ (hc _)]
  · simp [zsepF, hc]

section Generic

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : α → β → ℝ} {B K : ℝ}

omit [MeasurableSpace α] in
private theorem zsep_int_bound {h : β → ℝ} (hB : ∀ b, |h b| ≤ B) : |∫ b, h b ∂ν| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := h) (C := B)
    (Filter.Eventually.of_forall fun b ↦ by simpa only [Real.norm_eq_abs] using hB b)
  simpa using this

private theorem zsep_iint_integrable (hf : Measurable fun p : α × β ↦ f p.1 p.2)
    (hB : ∀ a b, |f a b| ≤ B) : Integrable (fun a ↦ ∫ b, f a b ∂ν) μ :=
  Integrable.of_bound hf.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun a ↦ by simpa using zsep_int_bound (ν := ν) (hB a))

/-- The iterated integrals of two bounded jointly measurable functions which differ by at most `K`
differ by at most `K`. -/
theorem zsep_iint_sub_le (hf : Measurable fun p : α × β ↦ f p.1 p.2)
    (hg : Measurable fun p : α × β ↦ g p.1 p.2) (hfB : ∀ a b, |f a b| ≤ B)
    (hgB : ∀ a b, |g a b| ≤ B) (hK : ∀ a b, |f a b - g a b| ≤ K) :
    |∫ a, ∫ b, f a b ∂ν ∂μ - ∫ a, ∫ b, g a b ∂ν ∂μ| ≤ K := by
  have hi : ∀ (h : α → β → ℝ), (Measurable fun p : α × β ↦ h p.1 p.2) → (∀ a b, |h a b| ≤ B) →
      ∀ a, Integrable (h a) ν := fun h hm hb a ↦
    Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun b ↦ by simpa using hb a b)
  rw [← integral_sub (zsep_iint_integrable hf hfB) (zsep_iint_integrable hg hgB)]
  have : ∀ a, ∫ b, f a b ∂ν - ∫ b, g a b ∂ν = ∫ b, (f a b - g a b) ∂ν := fun a ↦
    (integral_sub (hi f hf hfB a) (hi g hg hgB a)).symm
  simp_rw [this]
  exact zsep_int_bound (ν := μ) fun a ↦ zsep_int_bound (ν := ν) fun b ↦ hK a b

end Generic

/-- **The comparison of two families of cell matrices.** -/
theorem zsep_diff_le [NeZero d] (P : Measure (ℤ → ShellField d)) [IsProbabilityMeasure P]
    {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦc : ∀ i, Continuous (Φ i))
    (ξ : Vec d) (m n : ℤ) (s : Fin (r - 1) → ℤ) {K : ℝ}
    (hK : ∀ (B B' : Fin r → Mat d) (δ : ℝ), (∀ i, matrixOperatorNorm (B i - B' i) ≤ δ) →
      |crsepnPsi Φ ξ B - crsepnPsi Φ ξ B'| ≤ K * δ)
    (U₀ U₁ V₀ V₁ : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d)
    (hm₀ : Measurable fun p : (Fin d → ℤ) × (ℤ → ShellField d) ↦ V₀ p.1 p.2)
    (hm₁ : Measurable fun p : (Fin d → ℤ) × (ℤ → ShellField d) ↦ V₁ p.1 p.2)
    (h₀ : ∀ᵐ ω ∂P, ∀ x ∈ cube (0 : Vec d) (m - 2), V₀ (cellOf n x) ω = U₀ (cellOf n x) ω)
    (h₁ : ∀ᵐ ω ∂P, ∀ x ∈ cube (0 : Vec d) (m - 2), V₁ (cellOf n x) ω = U₁ (cellOf n x) ω)
    {δ : (ℤ → ShellField d) → ℝ} (hδ : Integrable δ P)
    (hUδ : ∀ᵐ ω ∂P, ∀ x ∈ cube (0 : Vec d) (m - 2),
      matrixOperatorNorm (U₀ (cellOf n x) ω - U₁ (cellOf n x) ω) ≤ δ ω) :
    |zsepI P Φ ξ m n s U₀ - zsepI P Φ ξ m n s U₁| ≤ K * ∫ ω, δ ω ∂P := by
  rw [zsepI_eq P Φ ξ m n s U₀ V₀ h₀, zsepI_eq P Φ ξ m n s U₁ V₁ h₁]
  set gG : Measure (Fin (r - 1) → Vec d) :=
    Measure.pi fun _ : Fin (r - 1) ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 : Measure (Vec d))
  have hint : ∀ V : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d,
      (Measurable fun p : (Fin d → ℤ) × (ℤ → ShellField d) ↦ V p.1 p.2) →
      Integrable (fun ω ↦ ∫ x₁, ∫ G, zsepF Φ ξ m n s V ω x₁ G ∂gG ∂crsepnUnif d (m - 2)) P :=
    fun V hV ↦ by
    have hF := measurable_zsepF hΦb hΦc ξ m n s hV
    have h1 : Measurable fun q : (( ℤ → ShellField d) × Vec d) × (Fin (r - 1) → Vec d) ↦
        zsepF Φ ξ m n s V q.1.1 q.1.2 q.2 := hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h2 : Measurable fun q : (ℤ → ShellField d) × Vec d ↦
        ∫ G, zsepF Φ ξ m n s V q.1 q.2 G ∂gG := h1.stronglyMeasurable.integral_prod_right'.measurable
    exact Integrable.of_bound h2.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
      (|CΦ| ^ r) (Filter.Eventually.of_forall fun ω ↦ by
        simpa using zsep_int_bound (ν := crsepnUnif d (m - 2)) fun x₁ ↦
          zsep_int_bound (ν := gG) fun G ↦ zsepF_abs_le hΦb ξ m n s V ω x₁ G)
  have h0mem : (0 : Vec d) ∈ cube (0 : Vec d) (m - 2) := by
    simp only [gndesc_mem_cube_iff, Pi.zero_apply, sub_self, abs_zero]; intro i; positivity
  rw [← integral_sub (hint V₀ hm₀) (hint V₁ hm₁)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (((hint V₀ hm₀).sub (hint V₁ hm₁)).abs) (hδ.const_mul K) ?_
  filter_upwards [h₀, h₁, hUδ] with ω hω0 hω1 hu
  have hcell : ∀ x ∈ cube (0 : Vec d) (m - 2), matrixOperatorNorm (V₀ (cellOf n x) ω - V₁ (cellOf n x) ω)
      ≤ δ ω := fun x hx ↦ by rw [hω0 x hx, hω1 x hx]; exact hu x hx
  have hKδ : 0 ≤ K * δ ω := (abs_nonneg _).trans (hK (fun _ ↦ V₀ (cellOf n 0) ω)
    (fun _ ↦ V₁ (cellOf n 0) ω) (δ ω) fun _ ↦ hcell 0 h0mem)
  have hmV : ∀ V : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d,
      (Measurable fun p : (Fin d → ℤ) × (ℤ → ShellField d) ↦ V p.1 p.2) →
      Measurable fun p : Vec d × (Fin (r - 1) → Vec d) ↦ zsepF Φ ξ m n s V ω p.1 p.2 :=
    fun V hV ↦ (measurable_zsepF hΦb hΦc ξ m n s hV).comp (measurable_const.prodMk measurable_id)
  refine zsep_iint_sub_le (μ := crsepnUnif d (m - 2)) (ν := gG) (B := |CΦ| ^ r) (hmV V₀ hm₀)
    (hmV V₁ hm₁) (fun x₁ G ↦ zsepF_abs_le hΦb ξ m n s V₀ ω x₁ G)
    (fun x₁ G ↦ zsepF_abs_le hΦb ξ m n s V₁ ω x₁ G) fun x₁ G ↦ ?_
  unfold zsepF
  split_ifs with hc
  · exact hK _ _ _ fun i ↦ hcell _ (hc i)
  · simpa using hKδ

/-- A nonnegative a.e. measurable function with `L¹` norm at most `ε` is integrable with integral at
most `ε`. -/
theorem zsep_integral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {δ : Ω → ℝ}
    (h0 : ∀ ω, 0 ≤ δ ω) (hm : AEMeasurable δ P) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm δ 1 P ≤ ENNReal.ofReal ε) : Integrable δ P ∧ ∫ ω, δ ω ∂P ≤ ε := by
  have hs : AEStronglyMeasurable δ P := hm.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hs] at h
  refine ⟨⟨hs, h.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hs]
  refine ENNReal.toReal_le_of_le_ofReal hε (le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) h)
  rw [Real.enorm_eq_ofReal (h0 ω)]

end

end IntermittentField
