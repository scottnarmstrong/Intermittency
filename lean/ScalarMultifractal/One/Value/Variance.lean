module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import Mathlib.Probability.Moments.Variance
public import ScalarMultifractal.Frozen.Defs.addressCell
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.cubeCells_measurableSet
import ScalarMultifractal.Typical.Address

/-! # The variance of the logarithms of the cell masses (Section 14.1, Step 7)

Source: `sections/14b-one.tex:219`. The reciprocal of the mass `P(Q_n(x))` has integral at most `3^{dn}`, the number
of cells. So `-n⁻¹ log P(Q_n(x))` is bounded in `L⁴(P)`, and it converges in `L²(P)`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

namespace One.Value

/-- Convergence to zero almost everywhere and a bound in `L⁴` give convergence to zero in `L²`. -/
private theorem tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {C : ℝ} (hm : ∀ n, AEStronglyMeasurable (f n) P)
    (h0 : ∀ᵐ x ∂P, Tendsto (fun n ↦ f n x) atTop (𝓝 0))
    (h4 : ∀ᶠ n in atTop, Integrable (fun x ↦ f n x ^ 4) P ∧ ∫ x, f n x ^ 4 ∂P ≤ C) :
    Tendsto (fun n ↦ ∫ x, f n x ^ 2 ∂P) atTop (𝓝 0) := by
  have hmin (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n ↦ ∫ x, min (f n x ^ 2) δ⁻¹ ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n x ↦ min (f n x ^ 2) δ⁻¹)
      (f := fun _ ↦ 0) (fun _ ↦ δ⁻¹) (fun n ↦ ((hm n).pow 2).inf aestronglyMeasurable_const) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · simpa using h
    · rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_right _ _
    · filter_upwards [h0] with x hx
      have h := (hx.pow 2).min (tendsto_const_nhds (x := δ⁻¹))
      rwa [zero_pow two_ne_zero, min_eq_left (by positivity)] at h
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (integral_nonneg fun x ↦ sq_nonneg _),
    fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (2 * (|C| + 1))
  have hδ : 0 < δ := by positivity
  have hδC : δ * C < ε / 2 := by
    calc δ * C ≤ δ * |C| := by gcongr; exact le_abs_self C
      _ < δ * (|C| + 1) := by gcongr; linarith
      _ = ε / 2 := by simp only [δ]; field_simp
  filter_upwards [h4, (hmin δ hδ).eventually_lt_const (half_pos hε)] with n ⟨hi, hC⟩ hn
  have hi' : Integrable (fun x ↦ min (f n x ^ 2) δ⁻¹) P :=
    Integrable.of_bound (((hm n).pow 2).inf aestronglyMeasurable_const) δ⁻¹ (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_right _ _)
  have hle : ∫ x, f n x ^ 2 ∂P ≤ ∫ x, min (f n x ^ 2) δ⁻¹ + δ * f n x ^ 4 ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) (hi'.add (hi.const_mul δ)) (ae_of_all _ fun x ↦ ?_)
    dsimp only
    obtain h | h := le_total (f n x ^ 2) δ⁻¹
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      have h1 : 1 ≤ δ * f n x ^ 2 := by simpa [hδ.ne'] using mul_le_mul_of_nonneg_left h hδ.le
      nlinarith [inv_pos.2 hδ, sq_nonneg (f n x)]
  rw [integral_add hi' (hi.const_mul δ), integral_const_mul] at hle
  linarith [mul_le_mul_of_nonneg_left hC hδ.le]

/-- The bound for the fourth power of `-n⁻¹ log w`, for a mass `w ∈ (0, 1]`. -/
private theorem log_div_pow_four_le {w t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    (-Real.log w / n) ^ 4 ≤ 8 * t ^ 4 + 192 * (Real.exp (-(n * t)) * w⁻¹) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ -Real.log w / n := div_nonneg (neg_nonneg.2 (Real.log_nonpos hw.le hw1)) (by positivity)
  set u := -Real.log w / n with hudef
  obtain h | h := le_total u t
  · have h1 := pow_le_pow_left₀ hu h 4
    have : 0 ≤ Real.exp (-(n * t)) * w⁻¹ := by positivity
    nlinarith [pow_nonneg ht 4]
  · have hv := sub_nonneg.2 h
    have h1 : (u - t) ^ 4 / 24 ≤ Real.exp (u - t) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (u - t) hv 4
    have h2 : Real.exp (u - t) ≤ Real.exp (-(n * t)) * w⁻¹ := by
      rw [← Real.exp_log (inv_pos.2 hw), ← Real.exp_add, Real.log_inv, show -Real.log w = n * u by
        rw [hudef]; field_simp]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h3 : u ^ 4 ≤ 8 * (t ^ 4 + (u - t) ^ 4) := by
      have := add_pow_le ht hv 4
      norm_num at this
      linarith
    linarith

variable {d : ℕ} {P : Measure (Vec d)}

/-- The mass of the cell of scale `-n` with the index of `x`. -/
private noncomputable def cellMass (P : Measure (Vec d)) (n : ℕ) (x : Vec d) : ℝ≥0∞ :=
  P (cube (latticePt (-(n : ℤ)) (cellOf (-(n : ℤ)) x)) (-(n : ℤ)))

private theorem measurable_cellMass (n : ℕ) : Measurable (cellMass P n) :=
  (measurable_of_countable fun z : Fin d → ℤ ↦ P (cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)))).comp
    (gndesc_measurable_cellOf _)

/-- The reciprocal of the mass of the cell of `x` has integral at most the number of cells. -/
private theorem lintegral_inv_cellMass_le (hP : P (cube 0 0)ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0) (n : ℕ) :
    ∫⁻ x, (cellMass P n x)⁻¹ ∂P ≤ 3 ^ (d * n) := by
  have h0 : latticePt 0 (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  have hn : -(n : ℤ) ≤ 0 := by omega
  let 𝒞 := cubeCells (0 : Fin d → ℤ) 0 (-(n : ℤ)) hn
  have hU : ∀ᵐ x ∂P, x ∈ ⋃ Q ∈ 𝒞, Q := by
    filter_upwards [Cells.ae_exists_mem_cube hfaces, measure_eq_zero_iff_ae_notMem.1 hP] with x hx hx0
    refine Set.mem_biUnion (Cells.addressCell_mem_cubeCells ⟨x, hx (-(n : ℤ))⟩ hn ?_) (Cells.mem_addressCell _)
    rw [h0]
    exact Set.notMem_compl_iff.1 hx0
  have hr : ∫⁻ x, (cellMass P n x)⁻¹ ∂P = ∫⁻ x in ⋃ Q ∈ 𝒞, Q, (cellMass P n x)⁻¹ ∂P := by
    rw [Measure.restrict_eq_self_of_ae_mem hU]
  rw [hr, lintegral_biUnion_finset (t := fun Q ↦ Q) (Cells.pairwiseDisjoint_cubeCells _ _ _ _)
    (cubeCells_measurableSet _ _ _ _)]
  refine (Finset.sum_le_card_nsmul 𝒞 _ 1 fun Q hQ ↦ ?_).trans_eq ?_
  · obtain ⟨w, rfl, -⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
    rw [setLIntegral_congr_fun (g := fun _ ↦ (P (cube (latticePt (-(n : ℤ)) w) (-(n : ℤ))))⁻¹)
      (cubeCells_measurableSet _ _ _ _ _ hQ) fun x hx ↦ by
        simp only [cellMass]; rw [cellOf_eq_of_mem hx], setLIntegral_const]
    exact ENNReal.inv_mul_le_one _
  · simp [𝒞, Cells.card_cubeCells]

/-- Almost every point has a cell of positive mass at every scale. -/
private theorem ae_cellMass_pos [IsProbabilityMeasure P] (hP : P (cube 0 0)ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0) :
    ∀ᵐ x ∂P, ∀ n, 0 < (cellMass P n x).toReal ∧ (cellMass P n x).toReal ≤ 1 := by
  refine ae_all_iff.2 fun n ↦ ?_
  filter_upwards [ae_lt_top (measurable_cellMass n).inv
    ((lintegral_inv_cellMass_le hP hfaces n).trans_lt (by simp)).ne] with x hx
  exact ⟨ENNReal.toReal_pos (fun h ↦ by simp [h] at hx) (measure_ne_top _ _), measureReal_le_one⟩

/-- The integral bound for the reciprocal masses, for real integrals. -/
private theorem integral_inv_cellMass_le (hP : P (cube 0 0)ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0) (n : ℕ) :
    Integrable (fun x ↦ (cellMass P n x).toReal⁻¹) P ∧ ∫ x, (cellMass P n x).toReal⁻¹ ∂P ≤ 3 ^ (d * n) := by
  have h := lintegral_inv_cellMass_le hP hfaces n
  have htop : ∫⁻ x, (cellMass P n x)⁻¹ ∂P ≠ ⊤ := (h.trans_lt (by simp)).ne
  have hm : Measurable fun x ↦ (cellMass P n x)⁻¹ := (measurable_cellMass n).inv
  simp only [← ENNReal.toReal_inv]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable htop, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm htop)]
  simpa using ENNReal.toReal_mono (by simp) h

/-- The logarithms of the masses of the cells are square integrable. -/
private theorem memLp_log_cellMass [IsProbabilityMeasure P] (hP : P (cube 0 0)ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0) (n : ℕ) :
    MemLp (fun x ↦ Real.log (cellMass P n x).toReal) 2 P := by
  have hm : AEStronglyMeasurable (fun x ↦ Real.log (cellMass P n x).toReal) P :=
    (measurable_cellMass n).ennreal_toReal.log.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 (((integral_inv_cellMass_le hP hfaces n).1.const_mul 2).mono' (hm.pow 2) ?_)
  filter_upwards [ae_cellMass_pos hP hfaces] with x hx
  obtain ⟨h0, h1⟩ := hx n
  have h := Real.pow_div_factorial_le_exp _ (neg_nonneg.2 (Real.log_nonpos h0.le h1)) 2
  rw [← Real.log_inv, Real.exp_log (inv_pos.2 h0), Real.log_inv, neg_sq] at h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  norm_num at h
  linarith

/-- `-n⁻¹ log P(Q_n(x)) → D₀ log 3` almost everywhere, by Lemma 10.2. -/
private theorem ae_tendsto_log_cellMass [IsProbabilityMeasure P] (hP : P (cube 0 0)ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0) {D0 : ℝ}
    (hD : IsExactDimensional P D0) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ ↦ -Real.log (cellMass P n x).toReal / n) atTop (𝓝 (D0 * Real.log 3)) := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  filter_upwards [localDim_cells d P (measure_mono_null (Set.compl_subset_compl.2 subset_closure) hP) hfaces, hD,
    measure_eq_zero_iff_ae_notMem.1 hP, ae_cellMass_pos hP hfaces] with x h1 h2 h0 hpos
  obtain ⟨hx, hl, hu⟩ := h1 (Set.notMem_compl_iff.1 h0)
  have h := tendsto_of_liminf_eq_limsup (hl.symm.trans h2.1) (hu.symm.trans h2.2)
  have e (n : ℕ) : -ENNReal.log (P (addressCell n ⟨x, hx n⟩)) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) =
      ((-Real.log (cellMass P n x).toReal * ((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) := by
    rw [EReal.coe_mul, EReal.coe_neg, ← ENNReal.log_pos_real' (hpos n).1]
    rfl
  simp only [e, EReal.tendsto_coe] at h
  refine (h.mul_const (Real.log 3)).congr fun n ↦ ?_
  rw [mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ h3, mul_one]

/-- The fourth moments of `-n⁻¹ log P(Q_n(x)) - a` are bounded for `n ≥ 1`. -/
private theorem integral_pow_four_le [IsProbabilityMeasure P] (hP : P (cube 0 0)ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0) (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x ↦ (-Real.log (cellMass P n x).toReal / n - a) ^ 4) P ∧
      ∫ x, (-Real.log (cellMass P n x).toReal / n - a) ^ 4 ∂P ≤ 64 * (d * Real.log 3) ^ 4 + 8 * a ^ 4 + 1536 := by
  obtain ⟨hi, hle⟩ := integral_inv_cellMass_le hP hfaces n
  let t : ℝ := d * Real.log 3
  have ht : 0 ≤ t := by positivity
  let g (x : Vec d) : ℝ := 64 * t ^ 4 + 8 * a ^ 4 + 1536 * Real.exp (-(n * t)) * (cellMass P n x).toReal⁻¹
  have hg : Integrable g P := (integrable_const _).add (hi.const_mul _)
  have hb : ∀ᵐ x ∂P, (-Real.log (cellMass P n x).toReal / n - a) ^ 4 ≤ g x := by
    filter_upwards [ae_cellMass_pos hP hfaces] with x hx
    have h1 := log_div_pow_four_le (hx n).1 (hx n).2 ht hn
    set u := -Real.log (cellMass P n x).toReal / n
    have h2 : (u - a) ^ 4 ≤ 8 * (u ^ 4 + a ^ 4) := by
      nlinarith [sq_nonneg (u + a), sq_nonneg (u - a), sq_nonneg (u ^ 2 - a ^ 2), sq_nonneg ((u + a) ^ 2),
        sq_nonneg (u * a), mul_nonneg (sq_nonneg (u + a)) (sq_nonneg (u - a)), mul_nonneg (sq_nonneg (u + a)) (sq_nonneg u),
        mul_nonneg (sq_nonneg (u + a)) (sq_nonneg a)]
    simp only [g]
    linarith
  have hexp : Real.exp (-(n * t)) * 3 ^ (d * n) = 1 := by
    rw [← Real.exp_log (show (0 : ℝ) < 3 ^ (d * n) by positivity), ← Real.exp_add, Real.log_pow, Real.exp_eq_one_iff]
    push_cast
    ring
  refine ⟨hg.mono' ?_ (hb.mono fun x hx ↦ ?_), (integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_) hg hb).trans ?_⟩
  · exact ((((measurable_cellMass n).ennreal_toReal.log.neg.div_const _).sub_const a).pow_const 4).aestronglyMeasurable
  · rwa [Real.norm_of_nonneg (by positivity)]
  · positivity
  · simp only [g]
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(n * t))).le
    linarith

end One.Value

open One.Value

/-- Step 7 of the proof of Theorem 3.22 (`14b-one.tex:219`), deterministic. Let `P` be a probability measure carried
by an open `V ⊆ D`, vanishing on the faces of all cells and exact dimensional of dimension `D₀`. Then the union `G_n`
of the open cells of scale `−n` has full `P`-mass, `X_n(x) = log P(Q_n(x))` on `G_n` (`0` off `G_n`, an a.e.
representative) is square integrable for every `n`, and `n⁻² Var_{x∼P}(X_n) → 0`. -/
theorem variance_log_cells_of_exactDim (d : ℕ) (P : Measure (Vec d)) [IsProbabilityMeasure P]
    (V : Set (Vec d)) (hV : IsOpen V) (hVD : V ⊆ cube 0 0) (hPV : P Vᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), P (frontier (cube (latticePt n z) n)) = 0)
    (D0 : ℝ) (hP : IsExactDimensional P D0) :
    let G : ℕ → Set (Vec d) := fun n ↦ {x | ∃ z : Fin d → ℤ,
      x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))}
    let X : ℕ → Vec d → ℝ := fun n x ↦
      @dite ℝ (x ∈ G n) (Classical.propDecidable _)
        (fun hx ↦ Real.log (P (addressCell n ⟨x, hx⟩)).toReal) (fun _ ↦ 0)
    (∀ n, P (G n)ᶜ = 0) ∧ (∀ n, MemLp (X n) 2 P) ∧
    Tendsto (fun n : ℕ ↦ variance (X n) P / ((n : ℝ) ^ 2)) atTop (𝓝 0) := by
  -- That `V` is open is not needed.
  have := hV
  intro G X
  have hP0 : P (cube 0 0)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.2 hVD) hPV
  have hG : ∀ᵐ x ∂P, ∀ n, x ∈ G n := (Cells.ae_exists_mem_cube hfaces).mono fun x hx n ↦ hx _
  have hX (n : ℕ) : X n =ᵐ[P] fun x ↦ Real.log (cellMass P n x).toReal := by
    filter_upwards [hG] with x hx
    exact dite_eq_left (hx n)
  refine ⟨fun n ↦ mem_ae_iff.1 (hG.mono fun x hx ↦ hx n),
    fun n ↦ (memLp_congr_ae (hX n)).2 (memLp_log_cellMass hP0 hfaces n), ?_⟩
  let f (n : ℕ) (x : Vec d) : ℝ := -Real.log (cellMass P n x).toReal / n - D0 * Real.log 3
  have hm (n : ℕ) : Measurable fun x ↦ -Real.log (cellMass P n x).toReal / n :=
    (measurable_cellMass n).ennreal_toReal.log.neg.div_const _
  have hlim : Tendsto (fun n ↦ ∫ x, f n x ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_sq (fun n ↦ ((hm n).sub_const _).aestronglyMeasurable) ?_
      ((eventually_ge_atTop 1).mono fun n hn ↦ integral_pow_four_le hP0 hfaces _ hn)
    filter_upwards [ae_tendsto_log_cellMass hP0 hfaces hP] with x hx
    simpa [f] using hx.sub_const (D0 * Real.log 3)
  refine squeeze_zero (fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) (fun n ↦ ?_) hlim
  have e : variance (X n) P / (n : ℝ) ^ 2 = variance (f n) P := by
    simp only [f]
    rw [variance_sub_const (hm n).aestronglyMeasurable, variance_congr (hX n)]
    have h : (fun x ↦ -Real.log (cellMass P n x).toReal / n) =
        fun x ↦ (-(n : ℝ)⁻¹) * Real.log (cellMass P n x).toReal := by funext x; ring
    rw [h, variance_const_mul]
    ring
  rw [e]
  exact variance_le_expectation_sq ((hm n).sub_const _).aestronglyMeasurable

end ScalarMultifractal
