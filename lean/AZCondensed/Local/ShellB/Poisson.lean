module

public import AZCondensed.Local.ShellB.Correction
public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.Prelim.Fractional.Besov
public import Algsuperdiff.Section4.Support.Dirichlet
public import Mathlib.MeasureTheory.Function.EssSup
import AZCondensed.Local.ShellB.PoissonPartition
import AZCondensed.Local.ShellB.PoissonRealization
import AZCondensed.Local.ShellB.ForcingNorm
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Local.ShellB.PoissonScaling
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Cover
import Mathlib.Analysis.Calculus.MeanValue
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! The mixed norm bound for the fresh-shell Poisson correction. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

section
variable (d J : ℕ)

variable (e_skew_poisson :
  let matrixFieldLInf (Q : Set (Vec d)) (K : CoeffField d) : ℝ≥0∞ :=
    essSup (fun x ↦ ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (K x))) (volume.restrict Q)
  let matrixDerivativeLInf (Q : Set (Vec d)) (D : Vec d → ShellField.MatrixDerivative d) : ℝ≥0∞ :=
    essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (D x))) (volume.restrict Q)
  ∃ C : ℝ, 0 < C ∧
    ∀ (z : Vec d) (k L : ℤ), L ≤ k →
    ∀ (F : VectorL2 (cube z k)) (v : H10Function (cube z k)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube z k)
        v.toH1Function (fun x ↦ -F x) →
    ∀ (K : CoeffField d),
      (∃ c : NNReal, LipschitzOnWith c K (cube z k)) →
      (∀ x ∈ cube z k, matTranspose (K x) = -K x) →
    ∀ (w : H10Function (cube z k)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube z k)
        w.toH1Function (fun x ↦ -matVecMul (K x) (v.grad x)) →
      let Q := cube z k
      let B := ((∑ᶠ i ∈ cellIndex d L k,
        ENNReal.ofReal ((3 : ℝ) ^ (-((L : ℝ) / 2))) *
        Prelim.besovNegNorm (1 / 4) (z + (3 : ℝ) ^ L • fun j ↦ (i j : ℝ)) L F ^ (2 : ℕ)) /
        (cellIndex d L k).ncard) ^ (1 / 2 : ℝ)
      Prelim.fracFullNorm L Q w.grad ≤
        ENNReal.ofReal C * (matrixFieldLInf Q K +
          ENNReal.ofReal ((3 : ℝ) ^ L) * matrixDerivativeLInf Q (fderiv ℝ K)) * B)

variable (e_one_besov_flux :
  ∃ C : ℝ, 0 < C ∧
    ∀ (y : Vec d) (n : ℤ) (ν : ℝ), 0 < ν →
    ∀ a b : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    (b = a ∨ b = fun x ↦ matTranspose (a x)) →
    ∀ f : H1Function (cube y n), IsDivFormWeakSolutionOn b (cube y n) f 0 →
    let S := ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 2) *
      ⨆ k : {k // k ∈ cellIndex d (n - (j : ℤ)) n},
        homogenizationAtom
          (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun i ↦ (k.1 i : ℝ)) (n - (j : ℤ))) a 1)
    let B := ENNReal.ofReal (2 * ν * vectorNormalizedL2On (cube y n) f.grad ^ 2) * S
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2)) *
      Prelim.besovNegNorm (1 / 4) y n (fun x ↦ matVecMul (b x - 1) (f.grad x)) ^ (2 : ℕ) ≤ B ∧
    B ≤ ENNReal.ofReal (C * homogenizationError y n (1 / 16) a 1 ^ 2 *
        ν * vectorNormalizedL2On (cube y n) f.grad ^ 2))

variable (e_local_fresh_perturbation :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ), L < i → i ≤ m →
    ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let q := freshComparisonWindow z x m i
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    ∀ j ∈ cellIndex d L q.2,
      let y := q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)
      let E := homogenizationError y L (1 / 16) (coeffField M.nu m ω) (sigmaBar M L)
      E = homogenizationError y L (1 / 16)
        (fun y ↦ coeffField M.nu L ω y + ShellField.sum (Finset.Ioc L m) ω y) (sigmaBar M L) ∧
      ENNReal.ofReal E ≤ (C : ℝ≥0∞) * Z * (1 + Z) ^ (2 : ℕ))

include e_one_besov_flux in
private theorem shellB_flux_bound_at_cell :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (m L k : ℤ) (z : Vec d) (_hLk : L ≤ k)
      (U : H1Function (cube z k)) (F : VectorL2 (cube z k)),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z k) U 0 →
      (F : Vec d → Vec d) =ᵐ[volume.restrict (cube z k)]
        (fun y ↦ matVecMul (1 - (sigmaBar M L)⁻¹ • coeffField M.nu m ω y) (U.grad y)) →
      ∀ j ∈ cellIndex d L k,
      let y := z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)
      let E := homogenizationError y L (1 / 16) (coeffField M.nu m ω) (sigmaBar M L)
      ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 2)) * Prelim.besovNegNorm (1 / 4) y L F ^ (2 : ℕ) ≤
        ENNReal.ofReal (C * E ^ 2 * (M.nu / sigmaBar M L) *
          vectorNormalizedL2On (cube y L) U.grad ^ 2) := by
  obtain ⟨C, hC, HC⟩ := e_one_besov_flux
  refine ⟨C, hC, ?_⟩
  intro M ω m L k z hLk U F hU hF j hj
  let y := z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)
  let R := cube y L
  let σ := sigmaBar M L
  let a : CoeffField d := fun y ↦ coeffField M.nu m ω y
  let b : CoeffField d := σ⁻¹ • a
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hR := Model.cube_isDomain y L
  have hsub : R ⊆ cube z k := (Prelim.cube_subset_cube_iff hLk y z).2 (by
    dsimp only [y]
    rw [add_sub_cancel_left]
    exact Prelim.latticePoint_margin hLk hj)
  let V := U.restrict hR.1 hsub
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hR.2.1
  have hmem (i j : Fin d) : MemLp (fun x ↦ b x i j) ⊤ (volume.restrict R) :=
    (ha.1 i j).const_smul σ⁻¹
  have hsym : ∀ᵐ x ∂volume.restrict R, b x + matTranspose (b x) = (2 * (M.nu / σ)) • (1 : Mat d) := by
    refine ae_of_all _ fun x ↦ ?_
    have h := ((Model.shell_series_ae M).2 ω m).2 x
    change symmPart (a x) = _ at h
    rw [symmPart_eq_smul_add_transpose] at h
    change σ⁻¹ • a x + matTranspose (σ⁻¹ • a x) = _
    rw [show matTranspose (σ⁻¹ • a x) = σ⁻¹ • matTranspose (a x) from by ext; rfl,
      ← smul_add, show a x + matTranspose (a x) =
        (2 : ℝ) • ((1 / 2 : ℝ) • (a x + matTranspose (a x))) by rw [smul_smul]; norm_num,
      h, smul_smul, smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hV : IsDivFormWeakSolutionOn b R V 0 := by
    have H := isDivFormWeakSolutionOn_restrict hR.1 hsub hU
    intro ϕ
    specialize H ϕ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at H ⊢
    change (∫ x in R, vecDot (matVecMul (σ⁻¹ • a x) (V.grad x)) (ϕ.toH1Function.grad x)) = 0
    simp only [smul_matVecMul, vecDot_smul_left, integral_const_mul]
    have H' : (∫ x in R, vecDot (matVecMul (a x) (V.grad x)) (ϕ.toH1Function.grad x)) = 0 := H
    rw [H', mul_zero]
  have Hd := HC y L (M.nu / σ) (div_pos M.nu_pos hσ) b b hmem hsym (Or.inl rfl) V hV
  have hF' : (F : Vec d → Vec d) =ᵐ[volume.restrict R]
      -(fun x ↦ matVecMul (b x - 1) (V.grad x)) := by
    filter_upwards [hF.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))] with x hx
    rw [hx, Pi.neg_apply, show b x = σ⁻¹ • a x from rfl, show V.grad x = U.grad x from rfl]
    rw [← show matVecMul (-(σ⁻¹ • a x - 1)) (U.grad x) =
      -matVecMul (σ⁻¹ • a x - 1) (U.grad x) from Matrix.neg_mulVec _ _, neg_sub]
  rw [← besovNegNorm_neg _ _ _ (fun x ↦ matVecMul (b x - 1) (V.grad x)),
    ← besovNegNorm_congr_ae _ _ _ hF'] at Hd
  refine Hd.1.trans (Hd.2.trans_eq ?_)
  rw [homogenizationError_normalized y L (1 / 16) a hσ]
  rfl

private theorem shellB_besov_cell_average (z : Vec d) (k L : ℤ) (hLk : L ≤ k)
    (F G : Vec d → Vec d) (hG : MemVectorL2 (cube z k) G) (D : ℝ≥0∞)
    (h : ∀ j ∈ cellIndex d L k,
      let y := z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)
      ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 2)) * Prelim.besovNegNorm (1 / 4) y L F ^ (2 : ℕ) ≤
        D * ENNReal.ofReal (vectorNormalizedL2On (cube y L) G ^ 2)) :
    ((∑ᶠ j ∈ cellIndex d L k,
        ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 2)) *
          Prelim.besovNegNorm (1 / 4) (z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L F ^ (2 : ℕ)) /
      (cellIndex d L k).ncard) ^ (1 / 2 : ℝ) ≤
        D ^ (1 / 2 : ℝ) * ENNReal.ofReal (vectorNormalizedL2On (cube z k) G) := by
  classical
  let V := fun j : Fin d → ℤ ↦ vectorNormalizedL2On (cube (z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L) G
  let I := cellIndex d L k
  have hn : 0 < I.ncard := by simpa only [I, Prelim.ncard_cellIndex hLk] using
    (pow_pos (by decide : (0 : ℕ) < 3) (d * (k - L).toNat))
  have hi := Set.finite_of_ncard_ne_zero hn.ne'
  have he : (∑ᶠ j ∈ I, ENNReal.ofReal (V j ^ 2)) = ENNReal.ofReal (∑ᶠ j ∈ I, V j ^ 2) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hi, finsum_mem_eq_finite_toFinset_sum _ hi,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg (V j)]
  have hs : (∑ᶠ j ∈ I, ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 2)) *
        Prelim.besovNegNorm (1 / 4) (z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L F ^ (2 : ℕ)) ≤
      D * (∑ᶠ j ∈ I, ENNReal.ofReal (V j ^ 2)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hi, finsum_mem_eq_finite_toFinset_sum _ hi, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ h j (hi.mem_toFinset.mp hj)
  refine (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hs I.ncard) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, he, ← ENNReal.ofReal_natCast I.ncard,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hn)]
  change (D * ENNReal.ofReal (latticeAverage z L k
    (fun y ↦ vectorNormalizedL2On (cube y L) G ^ 2))) ^ (1 / 2 : ℝ) = _
  rw [latticeAverage_vector_energy z k L hLk G hG,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_pow (show 0 ≤ vectorNormalizedL2On (cube z k) G from normalizedL2On_nonneg _ _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

include e_skew_poisson e_one_besov_flux e_local_fresh_perturbation in
/-- Equation (7.19). The skew Poisson bound and the averaged cell flux estimate control the mixed
norm of the correction gradient by the fresh norm and comparison errors. -/
theorem fresh_poisson_gradient_norm_le_of_inputs :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
      let q := freshComparisonWindow z x m i
      let Q := cube q.1 q.2
      let φ := freshComparisonCorrection M z x m i L hx ω η
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
      let σ := ENNReal.ofReal (sigmaBar M L)
      σ⁻¹ * Prelim.fracFullNorm L Q (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)) ≤
        (C : ℝ≥0∞) * κ * Z * (1 + Z) ^ (2 : ℕ) * X := by
  obtain ⟨C₁, hC₁, H₁⟩ := e_skew_poisson
  obtain ⟨C₂, hC₂, H₂⟩ := shellB_flux_bound_at_cell d e_one_besov_flux
  obtain ⟨C₃, H₃⟩ := e_local_fresh_perturbation
  refine ⟨Real.toNNReal C₁ * Real.toNNReal (Real.sqrt C₂) * C₃, ?_⟩
  intro M z x m i L hLi him hx hsub ω hω η ξ hξ q Q φ κ Z X σ
  have hLq : L ≤ q.2 := by dsimp [q, freshComparisonWindow]; split_ifs <;> omega
  obtain ⟨U, F, v, w, -, hUgrad, hU, hF, -, hwgrad, hv, hw⟩ :=
    fresh_poisson_realizations M z x m i L hx ω η
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  let K := ShellField.sum (Finset.Ioc L m) ω
  let K' := ShellField.translate z K
  let A := localCubeDerivNorm m K'
  let V := localCubeControl m K'
  have hA : 0 ≤ A := localCubeDerivNorm_nonneg _ _
  have hV : 0 ≤ V := localCubeControl_nonneg _ _
  have hsubQ := freshComparisonWindow_subset z x m i hx
  have hQ : IsOpenBoundedConvexDomain Q := isOpenBoundedConvexDomain_cubeSetAt q.1 q.2
  have hKD (y : Vec d) (hy : y ∈ Q) :
      ShellField.matrixDerivativeNorm (ShellField.deriv K y) ≤ A :=
    matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z m K (hsubQ hy)
  have hKV (y : Vec d) (hy : y ∈ Q) : Book.Ch02.matrixOperatorNorm (K y) ≤ V := by
    have hy' : y - z ∈ openCubeSet (originCube d m) := (mem_cubeSetAt_iff).1 (hsubQ hy)
    have H := Algsuperdiff.Section4.Provider.Annular.matrixOperatorNorm_le_localCubeControl_cubeSet
      m K' (openCubeSet_subset_cubeSet _ hy')
    rwa [show K' (y - z) = K y from by change K (y - z + z) = K y; rw [sub_add_cancel]] at H
  have hlip : ∃ c : NNReal, LipschitzOnWith c K Q := by
    refine ⟨Real.toNNReal ((d : ℝ) * A), Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy ↦ (K.hasFDerivAt y).hasFDerivWithinAt) (fun y hy ↦ ?_) hQ.2.2⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact (norm_le_dim_mul_matrixDerivativeNorm _).trans (mul_le_mul_of_nonneg_left (hKD y hy) (by positivity))
  have hsk := H₁ q.1 q.2 L hLq F v hv K hlip (fun y _ ↦ K.skew y) w hw
  let B := ((∑ᶠ j ∈ cellIndex d L q.2,
    ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 2)) *
      Prelim.besovNegNorm (1 / 4) (q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L F ^ (2 : ℕ)) /
      (cellIndex d L q.2).ncard) ^ (1 / 2 : ℝ)
  let c := (C₃ : ℝ≥0∞) * Z * (1 + Z) ^ (2 : ℕ)
  let D := ENNReal.ofReal C₂ * c ^ (2 : ℕ) * ENNReal.ofReal (M.nu / sigmaBar M L)
  have hb : B ≤ D ^ (1 / 2 : ℝ) * ENNReal.ofReal (vectorNormalizedL2On Q U.grad) := by
    refine shellB_besov_cell_average d q.1 q.2 L hLq F U.grad U.grad_memVectorL2 D ?_
    intro j hj
    have hf := H₂ M ω m L q.2 q.1 hLq U F hU hF j hj
    have hP := (H₃ M z x m i L hLi him hx hsub ω hω η ξ hξ j hj).2
    refine hf.trans ?_
    let E := homogenizationError (q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L
      (1 / 16) (coeffField M.nu m ω) (sigmaBar M L)
    let T := vectorNormalizedL2On (cube (q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L) U.grad
    have hE : 0 ≤ E := Real.sqrt_nonneg _
    have hratio : 0 ≤ M.nu / sigmaBar M L := div_nonneg M.nu_pos.le hσ.le
    change ENNReal.ofReal (C₂ * E ^ 2 * (M.nu / sigmaBar M L) * T ^ 2) ≤ _
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₂ * E ^ 2 * (M.nu / sigmaBar M L)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C₂ * E ^ 2),
      ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_pow hE]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hP _)) le_rfl) le_rfl
  have hGR : vectorNormalizedL2On Q U.grad =
      vectorNormalizedL2On Q (harmonicCubeGrad M z m ω η) := by
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    congr 2
    apply integral_congr_ae
    filter_upwards [hUgrad] with y hy
    rw [hy]
  have hX : ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L) *
      vectorNormalizedL2On Q U.grad) ≤ X := by
    rw [hGR]
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_left zero_le_one
  have hb' : B ≤ ENNReal.ofReal (Real.sqrt C₂) * c * X := by
    refine hb.trans ?_
    dsimp only [D]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rw [ENNReal.ofReal_rpow_of_nonneg hC₂.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg M.nu_pos.le hσ.le) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc (ENNReal.ofReal (Real.sqrt C₂) * c),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl hX
  have hKV' : essSup (fun y ↦ ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (K y))) (volume.restrict Q) ≤
      ENNReal.ofReal V :=
    essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hQ.isOpen.measurableSet
      (fun y hy ↦ ENNReal.ofReal_le_ofReal (hKV y hy)))
  have hKD' : essSup (fun y ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (fderiv ℝ K y)))
      (volume.restrict Q) ≤ ENNReal.ofReal A := by
    refine essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hQ.isOpen.measurableSet ?_)
    intro y hy
    change ENNReal.ofReal (ShellField.matrixDerivativeNorm (fderiv ℝ (fun x ↦ K x) y)) ≤ _
    rw [(K.hasFDerivAt y).fderiv]
    exact ENNReal.ofReal_le_ofReal (hKD y hy)
  have hκ : σ⁻¹ * (ENNReal.ofReal V + ENNReal.ofReal ((3 : ℝ) ^ L) * ENNReal.ofReal A) ≤ κ := by
    dsimp only [σ, κ, freshShellDerivativeNorm, V, A, K', K]
    rw [← ENNReal.ofReal_inv_of_pos hσ, ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_add hV (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hσ.le))
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (localCubeSecondDerivNorm_nonneg _ _))
  dsimp only at hsk
  have hb'' : ((∑ᶠ j ∈ cellIndex d L q.2,
    ENNReal.ofReal ((3 : ℝ) ^ (-((L : ℝ) / 2))) *
      Prelim.besovNegNorm (1 / 4) (q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L F ^ (2 : ℕ)) /
      (cellIndex d L q.2).ncard) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt C₂) * c * X := by
    simpa only [neg_div, B] using hb'
  have hfin := hsk.trans (mul_le_mul' (mul_le_mul' le_rfl (add_le_add hKV' (mul_le_mul' le_rfl hKD'))) hb'')
  rw [fracFullNorm_congr_ae L hwgrad] at hfin
  refine (mul_le_mul' le_rfl hfin).trans ?_
  calc
    _ = ENNReal.ofReal C₁ *
        (σ⁻¹ * (ENNReal.ofReal V + ENNReal.ofReal ((3 : ℝ) ^ L) * ENNReal.ofReal A)) *
        (ENNReal.ofReal (Real.sqrt C₂) * c * X) := by ring
    _ ≤ ENNReal.ofReal C₁ * κ * (ENNReal.ofReal (Real.sqrt C₂) * c * X) :=
      mul_le_mul' (mul_le_mul' le_rfl hκ) le_rfl
    _ = _ := by dsimp only [c]; push_cast; simp only [ENNReal.ofNNReal_toNNReal]; ring

end

end AZCondensed.Local
