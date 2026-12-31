module

public import IntermittentField.Genealogy.Translated.Cell
public import IntermittentField.Genealogy.Translated.Polar
public import IntermittentField.Genealogy.Translated.Space
public import IntermittentField.Genealogy.Descent.Moment
public import IntermittentField.Frozen.energyTensor_moment_le
public import IntermittentField.Frozen.vecDot_energyTensor
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Moment
import IntermittentField.Genealogy.Split.Seq
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Propagation.Law.Moment

/-! # Moments of the pairs `(𝔹_Q, 𝕐_Q)` at a translated point (`06:104-106`)

`E ‖(𝔹_{Q_i}, 𝕐_{Q_i})_i‖^q ≤ C` eventually, for every `q ≥ 2`: Lemma 9.1(1) for `𝔹` and
`energyTensor_moment_le` for the directional energies `e·𝕐e`, `e` among the polarization directions, both
with the factor `K` of the point law (`gncells_lintegral_cell`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The tuple `(𝔹_{Q_i}, 𝕐_{Q_i})_i` of matrices of the cells `Q_i` of scales `n i` containing the points
`u + r i`; this is the tuple `X N` of `tendsto_cells_translated`. -/
@[expose] noncomputable def gncellsX [NeZero d] (M : ABKModel d) (m : ℤ) {k : ℕ} (n : Fin k → ℤ)
    (r : Fin k → Vec d) (p : Vec d × (ℤ → ShellField d)) : Fin k → Mat d × Mat d := fun i ↦
  (cubeMatrix M.nu_pos m 0 (cube (latticePt (n i) (cellOf (n i) (p.1 + r i))) (n i)) p.2,
    energyTensor M m (cube (latticePt (n i) (cellOf (n i) (p.1 + r i))) (n i)) p.2)

theorem gncells_quad_energy_nonneg (M : ABKModel d) (m : ℤ) (q : Vec d) (k : ℤ)
    (hQ : cube q k ⊆ cube 0 m) (ω : ℤ → ShellField d) (e : Vec d) :
    0 ≤ vecDot e (matVecMul (energyTensor M m (cube q k) ω) e) := by
  have := neZero_of_model M
  rw [vecDot_energyTensor M m q k hQ ω e]
  exact mul_nonneg (inv_nonneg.2 (Annealed.sigmaBar M m).2.le)
    (compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))

/-- `‖x‖^q ≤ Σ_i ‖x i‖^q` for the sup norm. -/
theorem gncells_pi_rpow_le {ι : Type*} [Fintype ι] {F : Type*} [SeminormedAddCommGroup F] (x : ι → F)
    {q : ℝ} (hq : 0 < q) : ‖x‖ ^ q ≤ ∑ i, ‖x i‖ ^ q := by
  have h0 : 0 ≤ ∑ i, ‖x i‖ ^ q := Finset.sum_nonneg fun i _ ↦ by positivity
  have hle : ‖x‖ ≤ (∑ i, ‖x i‖ ^ q) ^ (1 / q) := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h0 _)).2 fun i ↦ ?_
    rw [← Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg h0 _) hq,
      ← Real.rpow_mul h0, one_div_mul_cancel hq.ne', Real.rpow_one]
    exact Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ q) (fun i _ ↦ by positivity) (Finset.mem_univ i)
  calc ‖x‖ ^ q ≤ ((∑ i, ‖x i‖ ^ q) ^ (1 / q)) ^ q := by gcongr
    _ = _ := by rw [← Real.rpow_mul h0, one_div_mul_cancel hq.ne', Real.rpow_one]

theorem gncells_prod_rpow_le {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    (x : F × G) (q : ℝ) : ‖x‖ ^ q ≤ ‖x.1‖ ^ q + ‖x.2‖ ^ q := by
  rw [Prod.norm_def]
  rcases max_cases ‖x.1‖ ‖x.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

/-- The scalar functionals of the cell at `y` whose `q`-th moments bound `‖(𝔹, 𝕐)‖^q`: `|𝔹|_F^q` (`none`) and the
directional energies `|e·𝕐e|^q`, `e` a polarization direction (`some ι`). -/
noncomputable def gncellsFun [NeZero d] (M : ABKModel d) (m n : ℤ) (q : ℝ) :
    Option (Fin d × Fin d × Bool) → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ
  | none, y, ω => matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ^ (q / 2)
  | some ι, y, ω => |vecDot (gncellsDir ι.1 ι.2.1 ι.2.2) (matVecMul (energyTensor M m
      (cube (latticePt n y) n) ω) (gncellsDir ι.1 ι.2.1 ι.2.2))| ^ q

theorem gncellsFun_nonneg [NeZero d] (M : ABKModel d) (m n : ℤ) (q : ℝ) (o) (y ω) :
    0 ≤ gncellsFun M m n q o y ω := by
  cases o with
  | none =>
    refine Real.rpow_nonneg ?_ _
    simp only [FirstOrder.dec_matInner_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  | some ι => exact Real.rpow_nonneg (abs_nonneg _) _

theorem gncellsFun_aemeasurable [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m) (q : ℝ) (o)
    (y : Fin d → ℤ) (hy : y ∈ cellIndex d n m) :
    AEMeasurable (gncellsFun M m n q o y) M.P.toMeasure := by
  have hsub := gncells_cube_sub hn hy
  cases o with
  | none =>
    have hB := gndesc_aemeasurable_cubeMatrix M m 0 (gnsplit_measurableSet_cube _ _) hsub
    have h1 : Measurable fun B : Mat d ↦ matInner B B ^ (q / 2) := by
      simp only [FirstOrder.dec_matInner_eq]; fun_prop
    exact h1.comp_aemeasurable hB
  | some ι =>
    exact ((continuous_abs.measurable.comp (equi_measurable_energyTensor M m n (latticePt n y) _ hsub)).pow_const q).aemeasurable

/-- **Pointwise bound** of `‖(𝔹, 𝕐)‖^q` by the functionals `gncellsFun`. -/
theorem gncells_norm_X_le [NeZero d] {k : ℕ} (M : ABKModel d) (m : ℤ) (n : Fin k → ℤ) (r : Fin k → Vec d)
    (p : Vec d × (ℤ → ShellField d)) {q : ℝ} (hq : 1 ≤ q) :
    ‖gncellsX M m n r p‖ ^ q ≤ ∑ i, (gncellsFun M m (n i) q none (cellOf (n i) (p.1 + r i)) p.2 +
      (Fintype.card (Fin d × Fin d × Bool) : ℝ) ^ (q - 1) * ∑ ι : Fin d × Fin d × Bool,
        gncellsFun M m (n i) q (some ι) (cellOf (n i) (p.1 + r i)) p.2) := by
  refine (gncells_pi_rpow_le _ (by linarith)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (gncells_prod_rpow_le _ q).trans (add_le_add (pglaw_norm_rpow_le _ (by linarith)) ?_)
  set E := energyTensor M m (cube (latticePt (n i) (cellOf (n i) (p.1 + r i))) (n i)) p.2
  have h1 : ‖E‖ ≤ ∑ ι : Fin d × Fin d × Bool, |vecDot (gncellsDir ι.1 ι.2.1 ι.2.2)
      (matVecMul E (gncellsDir ι.1 ι.2.1 ι.2.2))| := by
    simpa using gncells_norm_le E 0 (gncells_energyTensor_symm M m _ p.2) 0
  refine ((Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)).trans ?_)
  have := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := fun ι : Fin d × Fin d × Bool ↦
    |vecDot (gncellsDir ι.1 ι.2.1 ι.2.2) (matVecMul E (gncellsDir ι.1 ι.2.1 ι.2.2))|) hq
    (fun _ _ ↦ abs_nonneg _)
  simpa only [Finset.card_univ, gncellsFun] using this

/-- **Moments of the cell pairs**: for every `q ≥ 2`, `E ‖(𝔹_{Q_i}, 𝕐_{Q_i})_i‖^q` is eventually bounded. -/
theorem gncells_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ)
    (K R T : ℝ) (hK : 0 ≤ K) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (hT : ∀ᶠ N in atTop, ∀ i, height (M N).nu (γ N) cstar (m N) (n N i) ≤ T)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube (0 : Vec d) (m N - 2))
    (q : ℝ) (hq : 2 ≤ q) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ p, ENNReal.ofReal (‖gncellsX (M N) (m N) (n N) (r N) p‖ ^ q)
      ∂(μ N).prod (M N).P.toMeasure ≤ ENNReal.ofReal C := by
  have hne : NeZero d := ⟨by omega⟩
  have hκ : (2 / 3 : ℝ) < 5 / 6 ∧ (5 / 6 : ℝ) < 1 := by norm_num
  obtain ⟨Hs, hHs, Cb, γb, hγb, Hb⟩ := gndesc_moment d hd cstar hcstar (5 / 6) hκ T q hq
  obtain ⟨Hs', hHs', He⟩ := energyTensor_moment_le d hd cstar hcstar (5 / 6) hκ
  obtain ⟨γe, hγe, He2⟩ := He q (by linarith)
  obtain ⟨Ce, He3⟩ := He2 T
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set c : ℝ := (Fintype.card (Fin d × Fin d × Bool) : ℝ) ^ (q - 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨k * (K * max Cb 0 + c * ((Fintype.card (Fin d × Fin d × Bool) : ℝ) * (K * max Ce 0))), ?_⟩
  filter_upwards [hT, (tendsto_order.1 hγ0).2 (min γb γe) (lt_min hγb hγe),
    (pglaw_blockLength_atTop (κ := 5 / 6) (by norm_num) hγ hγ0).eventually_ge_atTop
      (max Hs Hs' * (1 + R'))] with N hT' hγN hblock
  have := hμ N
  set P := (μ N).prod (M N).P.toMeasure with hP
  have hb1 : Hs * (1 + R') ≤ blockLength (5 / 6) (γ N) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hblock
  have hb2 : Hs' * (1 + R') ≤ blockLength (5 / 6) (γ N) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hblock
  have hmeas : ∀ i o, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      gncellsFun (M N) (m N) (n N i) q o (cellOf (n N i) (p.1 + r N i)) p.2) P := fun i o ↦
    gncells_aemeasurable_cell (M N) (hn N i) (r N i) (hr N i) _
      fun y hy ↦ gncellsFun_aemeasurable (M N) (by linarith [hn N i]) q o y hy
  have hint : ∀ i o, ∫⁻ p, ENNReal.ofReal (gncellsFun (M N) (m N) (n N i) q o
      (cellOf (n N i) (p.1 + r N i)) p.2) ∂P ≤ ENNReal.ofReal (K * match o with
        | none => max Cb 0 | some _ => max Ce 0) := fun i o ↦ by
    refine (gncells_lintegral_cell (M N) hK (hn N i) (hdens N) (r N i) (hr N i)
      (gncellsFun (M N) (m N) (n N i) q o) (fun y hy ↦
        gncellsFun_aemeasurable (M N) (by linarith [hn N i]) q o y (gncells_cellIndex_mono (hn N i) hy))
      (gncellsFun_nonneg _ _ _ _ o)).trans ?_
    rw [ENNReal.ofReal_mul hK]
    refine mul_le_mul_right ?_ _
    cases o with
    | none =>
      refine (Hb R' hR'0 (γ N) (hγ N) ((lt_min_iff.1 hγN).1.le) hb1 (M N) (hM N) (hRot N) (n N i) (m N)
        (hn N i) ((hϱ N i).trans (le_max_left _ _)) (hT' i)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    | some ι =>
      have h0 := He3 R' hR'0 (γ N) (hγ N) ((lt_min_iff.1 hγN).2.le) hb2 (M N) (hM N) (hRot N)
        (gncellsDir ι.1 ι.2.1 ι.2.2) (gncells_vecNorm_dir _ _ _) (n N i) (m N) (by linarith [hn N i])
        ((hϱ N i).trans (le_max_left _ _)) (hT' i)
      refine le_trans (le_of_eq ?_) (h0.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      refine lintegral_congr fun ω ↦ ?_
      congr 2
      funext y
      simp only [gncellsFun]
      rw [abs_of_nonneg (gncells_quad_energy_nonneg (M N) (m N) _ _ ((gncells_cube_sub (by linarith [hn N i])
        (gncells_cellIndex_mono (hn N i) y.2)).trans le_rfl) ω _)]
  have hCb0 : 0 ≤ K * max Cb 0 := mul_nonneg hK (le_max_right _ _)
  have hCe0 : 0 ≤ K * max Ce 0 := mul_nonneg hK (le_max_right _ _)
  set ι₀ := Fin d × Fin d × Bool
  set f : Fin k → Option ι₀ → Vec d × (ℤ → ShellField d) → ℝ := fun i o p ↦
    gncellsFun (M N) (m N) (n N i) q o (cellOf (n N i) (p.1 + r N i)) p.2 with hf
  have hf0 : ∀ i o p, 0 ≤ f i o p := fun i o p ↦ gncellsFun_nonneg _ _ _ _ o _ _
  have hrw : ∀ p, ENNReal.ofReal (∑ i, (f i none p + c * ∑ ι : ι₀, f i (some ι) p)) =
      ∑ i, (ENNReal.ofReal (f i none p) + ENNReal.ofReal c * ∑ ι : ι₀, ENNReal.ofReal (f i (some ι) p)) :=
    fun p ↦ by
      have hs : ∀ i, 0 ≤ ∑ ι : ι₀, f i (some ι) p := fun i ↦ Finset.sum_nonneg fun ι _ ↦ hf0 i _ p
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ add_nonneg (hf0 i none p) (mul_nonneg hc0 (hs i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_add (hf0 i none p) (mul_nonneg hc0 (hs i)), ENNReal.ofReal_mul hc0,
        ENNReal.ofReal_sum_of_nonneg fun ι _ ↦ hf0 i _ p]
  have hmeasS : ∀ i, AEMeasurable (fun p ↦ ∑ ι : ι₀, ENNReal.ofReal (f i (some ι) p)) P := fun i ↦
    Finset.aemeasurable_fun_sum _ fun ι _ ↦ (hmeas i (some ι)).ennreal_ofReal
  calc ∫⁻ p, ENNReal.ofReal (‖gncellsX (M N) (m N) (n N) (r N) p‖ ^ q) ∂P
      ≤ ∫⁻ p, ∑ i, (ENNReal.ofReal (f i none p) +
          ENNReal.ofReal c * ∑ ι : ι₀, ENNReal.ofReal (f i (some ι) p)) ∂P :=
        lintegral_mono fun p ↦ (hrw p) ▸ ENNReal.ofReal_le_ofReal (gncells_norm_X_le _ _ _ _ p (by linarith))
    _ = ∑ i, (∫⁻ p, ENNReal.ofReal (f i none p) ∂P +
          ENNReal.ofReal c * ∑ ι : ι₀, ∫⁻ p, ENNReal.ofReal (f i (some ι) p) ∂P) := by
        refine (lintegral_finsetSum' Finset.univ fun i _ ↦ ?_).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        · exact (hmeas i none).ennreal_ofReal.add ((hmeasS i).const_mul _)
        rw [lintegral_add_left' (hmeas i none).ennreal_ofReal, lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun ι _ ↦ (hmeas i (some ι)).ennreal_ofReal]
    _ ≤ ∑ i : Fin k, (ENNReal.ofReal (K * max Cb 0) +
          ENNReal.ofReal c * ∑ ι : ι₀, ENNReal.ofReal (K * max Ce 0)) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add (hint i none)
          (mul_le_mul_right (Finset.sum_le_sum fun ι _ ↦ hint i (some ι)) _)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_add hCb0
          (mul_nonneg hc0 (mul_nonneg (Nat.cast_nonneg _) hCe0)), ENNReal.ofReal_mul hc0,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end IntermittentField
