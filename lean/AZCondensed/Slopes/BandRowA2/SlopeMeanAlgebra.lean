module

public import AZCondensed.Slopes.BandRowA2.GridMeans
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! The Cauchy–Schwarz estimate for the mean slope and its scalar part. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem integral_bound_by_L2_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y F : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hF : AEStronglyMeasurable F μ) (hdom : ∀ ω, |F ω| ≤ X ω * Y ω) :
    Integrable F μ ∧ ENNReal.ofReal |∫ ω, F ω ∂μ| ≤ eLpNorm X 2 μ * eLpNorm Y 2 μ := by
  let G := fun ω ↦ X ω * Y ω
  have hG : Integrable G μ := hX.integrable_mul hY
  have hbound (ω : Ω) : ‖F ω‖ ≤ G ω := hdom ω
  refine ⟨hG.mono' hF (.of_forall hbound), ?_⟩
  have : ENNReal.HolderTriple 2 2 1 := inferInstance
  calc
    _ = ‖∫ ω, F ω ∂μ‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ ω, ‖F ω‖ₑ ∂μ := enorm_integral_le_lintegral_enorm F
    _ ≤ ∫⁻ ω, ‖G ω‖ₑ ∂μ := lintegral_mono fun ω ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hbound ω).trans (le_abs_self _))
    _ = eLpNorm G 1 μ := (eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable).symm
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hX.aestronglyMeasurable hY.aestronglyMeasurable

private theorem abs_latticeAverage_le_of_grid_bound {k m : ℤ} (hkm : k ≤ m)
    (z : Vec d) (f : Vec d → ℝ) (C : ℝ)
    (h : ∀ a ∈ cellIndex d k m, |f (z + triadicLatticePoint k a)| ≤ C) :
    |latticeAverage z k m f| ≤ C := by
  classical
  have hpos : 0 < (cellIndex d k m).ncard := by rw [Prelim.ncard_cellIndex hkm]; positivity
  have hfin := Set.finite_of_ncard_ne_zero hpos.ne'
  unfold latticeAverage
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (cellIndex d k m).ncard)]
  apply (div_le_iff₀ (Nat.cast_pos.2 hpos)).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a ha ↦
    h a (hfin.mem_toFinset.1 ha)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, mul_comm]

private theorem latticeAverage_const_grid {k m : ℤ} (hkm : k ≤ m)
    (z : Vec d) (C : ℝ) : latticeAverage z k m (fun _ ↦ C) = C := by
  classical
  have hpos : 0 < (cellIndex d k m).ncard := by rw [Prelim.ncard_cellIndex hkm]; positivity
  have hfin := Set.finite_of_ncard_ne_zero hpos.ne'
  simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
    nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin]
  exact mul_div_cancel_left₀ C (Nat.cast_ne_zero.mpr hpos.ne')

private theorem slopeMean_entry_error (M : ABKModel d) (m L c : ℤ) (z z' : Vec d) (i j : Fin d)
    (A B E : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : AEMeasurable (observationVector M (c - 2) (Pi.single i 1) none z' c z') M.P.toMeasure)
    (hη₂ : eLpNorm (fun ω ↦ vecNorm
      (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω - Pi.single i 1))
      2 M.P.toMeasure ≤ ENNReal.ofReal A)
    (hSigma : AEMeasurable (twoLevelSigma M m L c z z') M.P.toMeasure)
    (hSigma₂ : eLpNorm (fun ω ↦ matrixOperatorNorm (twoLevelSigma M m L c z z' ω))
      2 M.P.toMeasure ≤ ENNReal.ofReal B)
    (hR : Integrable (fun ω ↦ volumeAverage (cube z' (c - 2))
      (fun x ↦ threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1) x i)) M.P.toMeasure)
    (hRE : (∫ ω, |volumeAverage (cube z' (c - 2))
      (fun x ↦ threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1) x i)|
      ∂M.P.toMeasure) ≤ E) :
    |(∫ ω, twoLevelSigma M m L c z z' ω i j ∂M.P.toMeasure) -
      (∫ ω, vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
        (matVecMul (twoLevelSigma M m L c z z' ω) (Pi.single j 1)) +
        volumeAverage (cube z' (c - 2))
          (fun x ↦ threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1) x i)
        ∂M.P.toMeasure)| ≤ A * B + E := by
  let μ := M.P.toMeasure
  let e : Vec d := Pi.single j 1
  let e' : Vec d := Pi.single i 1
  let η := observationVector M (c - 2) e' none z' c z'
  let Sigma := twoLevelSigma M m L c z z'
  let R (ω : ℤ → ShellField d) := volumeAverage (cube z' (c - 2))
    (fun x ↦ threeScaleRemainderGrad M m L c z z' ω e x i)
  let F (ω : ℤ → ShellField d) := vecDot (e' - η ω) (matVecMul (Sigma ω) e)
  have he : vecNorm e = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin d ↦ ℝ) j 1‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hX : MemLp (fun ω ↦ vecNorm (η ω - e')) 2 μ := hη₂.trans_lt ENNReal.ofReal_lt_top
  have hY : MemLp (fun ω ↦ matrixOperatorNorm (Sigma ω)) 2 μ :=
    hSigma₂.trans_lt ENNReal.ofReal_lt_top
  have hF : AEStronglyMeasurable F μ := by
    have hc : Continuous (fun t : Vec d × Mat d ↦ vecDot t.1 (matVecMul t.2 e)) := by
      change Continuous (fun t : Vec d × Mat d ↦ t.1 ⬝ᵥ t.2.mulVec e)
      exact continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_const)
    exact (hc.measurable.comp_aemeasurable ((aemeasurable_const.sub hη).prodMk hSigma)).aestronglyMeasurable
  have hdom (ω : ℤ → ShellField d) : |F ω| ≤ vecNorm (η ω - e') * matrixOperatorNorm (Sigma ω) := by
    have hrev : vecNorm (e' - η ω) = vecNorm (η ω - e') :=
      norm_sub_rev (WithLp.toLp 2 e' : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (η ω))
    refine (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans ?_
    rw [hrev]
    apply mul_le_mul_of_nonneg_left _ (vecNorm_nonneg _)
    simpa only [he, mul_one] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (Sigma ω) e
  obtain ⟨hFI, hFe⟩ := integral_bound_by_L2_product hX hY hF hdom
  have hFle : |∫ ω, F ω ∂μ| ≤ A * B := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).1
    rw [ENNReal.ofReal_mul hA]
    exact hFe.trans (mul_le_mul' hη₂ hSigma₂)
  have hmij : AEStronglyMeasurable (fun ω ↦ Sigma ω i j) μ :=
    ((measurable_pi_apply j).comp_aemeasurable
      ((measurable_pi_apply i).comp_aemeasurable hSigma)).aestronglyMeasurable
  have hSigmaij : Integrable (fun ω ↦ Sigma ω i j) μ :=
    (hY.integrable (by norm_num)).mono' hmij
      (.of_forall fun ω ↦ abs_entry_le_matrixOperatorNorm (Sigma ω) i j)
  have hRI : Integrable R μ := hR
  have hpair (ω : ℤ → ShellField d) :
      vecDot (η ω) (matVecMul (Sigma ω) e) = Sigma ω i j - F ω := by
    have hentry : e' ⬝ᵥ (Sigma ω).mulVec e = Sigma ω i j := by
      change Pi.single i (1 : ℝ) ⬝ᵥ (Sigma ω).mulVec (Pi.single j 1) = _
      rw [single_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, one_mul]
    change η ω ⬝ᵥ (Sigma ω).mulVec e = Sigma ω i j - (e' - η ω) ⬝ᵥ (Sigma ω).mulVec e
    rw [sub_dotProduct, hentry, sub_sub_cancel]
  change |(∫ ω, Sigma ω i j ∂μ) - (∫ ω, vecDot (η ω) (matVecMul (Sigma ω) e) + R ω ∂μ)| ≤ _
  simp_rw [hpair]
  have hsub : Integrable (fun ω ↦ Sigma ω i j - F ω) μ := hSigmaij.sub hFI
  rw [integral_add hsub hRI, integral_sub hSigmaij hFI]
  have hRe : |∫ ω, R ω ∂μ| ≤ E := abs_integral_le_integral_abs.trans hRE
  rw [show (∫ ω, Sigma ω i j ∂μ) - ((∫ ω, Sigma ω i j ∂μ) - (∫ ω, F ω ∂μ) + (∫ ω, R ω ∂μ)) =
    (∫ ω, F ω ∂μ) - (∫ ω, R ω ∂μ) by ring]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add hFle (by simpa only [abs_neg] using hRe))

/-- The expected slope is controlled entry by entry using the comparison
identity, the two second moments, and the coordinate remainder bound. -/
theorem slope_average_bias_bound_of_cell_moments [NeZero d]
    (M : ABKModel d) (m L c : ℤ) (hcL : c ≤ L) (hLm : L ≤ m)
    (δ A B E D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdec : ∀ i j : Fin d, δ * vecDot (Pi.single i 1 : Vec d) (Pi.single j 1) =
      latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
        ∫ ω, vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
          (matVecMul (twoLevelSigma M m L c z z' ω) (Pi.single j 1)) +
        vecDot (Pi.single i 1) (volumeAverageVec (cube z' (c - 2))
          (threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1))) ∂M.P.toMeasure)))
    (hcell : ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      let Sigma := twoLevelSigma M m L c z z'
      AEMeasurable Sigma M.P.toMeasure ∧
        eLpNorm (fun ω ↦ matrixOperatorNorm (Sigma ω)) 2 M.P.toMeasure ≤ ENNReal.ofReal B ∧
      ∀ i j : Fin d,
        let η := observationVector M (c - 2) (Pi.single i 1) none z' c z'
        let R := fun ω ↦ volumeAverage (cube z' (c - 2))
          (fun x ↦ threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1) x i)
        AEMeasurable η M.P.toMeasure ∧
          eLpNorm (fun ω ↦ vecNorm (η ω - Pi.single i 1)) 2 M.P.toMeasure ≤ ENNReal.ofReal A ∧
          Integrable R M.P.toMeasure ∧ (∫ ω, |R ω| ∂M.P.toMeasure) ≤ E ∧
          |∫ ω, Sigma ω i j ∂M.P.toMeasure| ≤ D) :
    let S : Mat d := fun i j ↦ latticeAverage 0 (L - 2) (m - 2)
      (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
        ∫ ω, twoLevelSigma M m L c z z' ω i j ∂M.P.toMeasure))
    matrixOperatorNorm (S - δ • (1 : Mat d)) ≤ (d : ℝ) ^ 2 * (A * B + E) ∧
      |δ| ≤ A * B + E + D := by
  intro S
  have hc : c - 2 ≤ L - 2 := by omega
  have hL : L - 2 ≤ m - 2 := by omega
  let G (i j : Fin d) (z z' : Vec d) :=
    ∫ ω, twoLevelSigma M m L c z z' ω i j ∂M.P.toMeasure
  let F (i j : Fin d) (z z' : Vec d) :=
    ∫ ω, vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
      (matVecMul (twoLevelSigma M m L c z z' ω) (Pi.single j 1)) +
      volumeAverage (cube z' (c - 2))
        (fun x ↦ threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1) x i) ∂M.P.toMeasure
  have he (i j : Fin d) : (δ • (1 : Mat d)) i j =
      latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (F i j z)) := by
    have H := hdec i j
    have hd (v : Vec d) : vecDot (Pi.single i 1) v = v i := by
      change Pi.single i (1 : ℝ) ⬝ᵥ v = v i
      rw [single_dotProduct, one_mul]
    simp only [hd, volumeAverageVec] at H
    have hI : (Pi.single j 1 : Vec d) i = (1 : Mat d) i j := by
      classical
      simp only [Matrix.one_apply, Pi.single_apply]
    simpa only [Matrix.smul_apply, smul_eq_mul, hI, F] using H
  have hEntry (i j : Fin d) : |(S - δ • (1 : Mat d)) i j| ≤ A * B + E := by
    rw [Matrix.sub_apply, he]
    change |latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (G i j z)) -
      latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (F i j z))| ≤ _
    rw [← band_row_latticeAverage_sub hL]
    apply abs_latticeAverage_le_of_grid_bound hL
    intro a ha
    rw [zero_add, ← band_row_latticeAverage_sub hc]
    apply abs_latticeAverage_le_of_grid_bound hc
    intro b hb
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    obtain ⟨hSigma, hSigma₂, H⟩ := hcell a ha b hb
    obtain ⟨hη, hη₂, hR, hRE, _⟩ := H i j
    exact slopeMean_entry_error M m L c z z' i j A B E hA hB hη hη₂ hSigma hSigma₂ hR hRE
  constructor
  · have H := matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries
      (S - δ • (1 : Mat d)) 0
    simp only [matrixOperatorNorm_zero, zero_add, Matrix.zero_apply, sub_zero] at H
    refine H.trans ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hEntry i j).trans_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, pow_two, mul_assoc]
  · let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hS : |S i i| ≤ D := by
      apply abs_latticeAverage_le_of_grid_bound hL
      intro a ha
      rw [zero_add]
      apply abs_latticeAverage_le_of_grid_bound hc
      intro b hb
      exact ((hcell a ha b hb).2.2 i i).2.2.2.2
    have hD₀ : |S i i - δ| ≤ A * B + E := by
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
        using hEntry i i
    have hs : |δ| ≤ |S i i - δ| + |S i i| := calc
      _ = |S i i + (-(S i i - δ))| := congrArg abs (by ring)
      _ ≤ |S i i| + |-(S i i - δ)| := abs_add_le _ _
      _ = _ := by rw [abs_neg, add_comm]
    exact hs.trans (add_le_add hD₀ hS)

end AZCondensed.Slopes
