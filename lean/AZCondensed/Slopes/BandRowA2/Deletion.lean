module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Events
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.threeScaleLadder
import AZCondensed.Slopes.BandRowA2.SlopeStatistics
public import AZCondensed.Slopes.BandRowA.DeletionIdentity
public import AZCondensed.Defs.Interface.FreshTensorAt
public import AZCondensed.Defs.Interface.ShellTensor
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AZCondensed.Slopes.BandRowA2.ShellFactors
import AZCondensed.Slopes.BandRowA.DeletionMoments
import AZCondensed.Prelim.Grid.Cover
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Quantitative estimates for removing one shell from the fresh product. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

/-- Equation (8.32). The difference has an operator-norm moment bounded by a constant times √(qγ).
Proposition 8.4 (upper deletion) removes the shell from the upper factor.
Proposition 8.4 (lower deletion) removes it from the lower factor. -/
theorem topFreshProduct_deletion_estimate_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_g_fresh_T_shells : ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
    Continuous (freshTensorAt M z m g ω) ∧
    (∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
    (∀ x : cube z m, freshTensorAt M z m g ω x =
      (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (l_app_shell :
      let zpow_smul_mem_cube (z : Vec d) (m k : ℤ) (x : cube z m) :
          (3 : ℝ) ^ (-k) • x.1 ∈ cube ((3 : ℝ) ^ (-k) • z) (m - k) := by
        rw [Prelim.mem_cube_iff_coord]
        intro i
        have h := Prelim.mem_cube_iff_coord.1 x.2 i
        have hpos : 0 < (3 : ℝ) ^ (-k) := by positivity
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hpos]
        rw [show m - k = -k + m by omega, zpow_add₀ (by norm_num)]
        linarith only [mul_lt_mul_of_pos_left h hpos]
      ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    (∀ j : ShellField d,
      Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x)) ∧
    (∀ x : cube z m,
      Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
      Integrable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      (∫ ω, oneShellTensorAt z m (ω k) x ∂M.P.toMeasure) = 0) ∧
    (∀ (ω : ℤ → ShellField d) (e : Vec d) (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m (ω k) x) e)) =
      -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (ω k x) e))) ∧
    Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        (3 : ℝ) ^ (-γ * k) • oneShellTensorAt z m (ω k) x) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) (ω 0)
          ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩) M.P.toMeasure ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k))) ∧
    (∀ x y : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
          Book.Ch02.vecNorm (x.1 - y.1))) ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N) (q : ℝ), 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))))
    (e_g_fresh_one_shell : ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    ∀ x : cube z m,
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    ∀ q : ℝ, 1 ≤ q →
    AEStronglyMeasurable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
      (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k)))
    (e_local_sigma : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
      sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
      ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (e_slopes_matrix_norm : ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ C₀⁻¹ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ (i : ℕ) (m L c : ℤ), scales[i]? = some m → scales[i + 1]? = some L →
      scales[i + 2]? = some c →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let T := fun ω ↦ freshPairMatrix M z z' L c ω - 1
    let P := freshPairMatrix M 0 z m L
    let μ := M.P.toMeasure
    eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + T ω) * P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ * (blockLength γ : ℝ))) ∧
    C * Real.sqrt (q * γ * (blockLength γ : ℝ)) ≤ C * Real.sqrt q / p) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let m := ladderScale g₀ (blockLength γ) k
    let L := m - blockLength γ
    let c := m - ((J : ℤ) + 1) * blockLength γ
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    ∀ l : ℤ, c < l → l ≤ m →
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let D := fun ω ↦ topFreshProduct M z z' m L c ω -
      topFreshProductDeleteShell M z z' m L c l ω
    (∀ ω, D ω = if L < l then
      freshPairMatrix M z z' L c ω * ((sigmaBar M L)⁻¹ •
        volumeAverageMat (cube z (L - 2)) (oneShellTensor 0 m (ω l)))
      else ((sigmaBar M c)⁻¹ • volumeAverageMat (cube z' (c - 2)) (oneShellTensor z L (ω l))) *
        freshPairMatrix M 0 z m L ω) ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      eLpNorm (fun ω ↦ matrixOperatorNorm (D ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  dsimp only at l_app_shell
  obtain ⟨_, _, Happ⟩ := l_app_shell
  obtain ⟨K, hK, Hmoment⟩ := e_g_fresh_one_shell
  obtain ⟨C₀, hC₀, γs, hγs, hγs', Hσ⟩ := e_local_sigma
  obtain ⟨A, γa, hA, hγa, Ha⟩ := e_slopes_matrix_norm
  let B := (d : ℝ) ^ 2 * K * (8 * cstar ^ (-(1 / 2 : ℝ)))
  have hB : 0 < B := by
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    exact mul_pos (mul_pos (pow_pos hd _) hK) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hcstar.1 _))
  refine ⟨C₀, hC₀, (1 + 2 * A) * B, min γs γa, by positivity, lt_min hγs hγa,
    (min_le_left _ _).trans hγs', ?_⟩
  intro γ hγ hγle p hp hrange M hM hR n g₀ hg₀ hg₁ k hk m L c a ha b hb l hcl hlm z z' D
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
  have hcL : c ≤ L := by
    dsimp only [c, L]
    linarith only [mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh]
  have hLm : L ≤ m := sub_le_self _ hh
  have hmc : m - c ≤ 3 * (J : ℤ) * blockLength γ := by
    dsimp only [c]
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by omega) hh
  obtain ⟨htop, hmid, hfine⟩ := band_row_top_triple n g₀ (blockLength γ) J k hJ hk hh hg₀
  have hz : z ∈ cube 0 (m - 2) := by
    change z ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (m - 2))
    rw [zero_vadd]
    exact ha
  have hz' : z' ∈ cube z (L - 2) := by
    change z + triadicLatticePoint (c - 2) b ∈ z +ᵥ openCubeSet (originCube d (L - 2))
    exact ⟨triadicLatticePoint (c - 2) b, hb, rfl⟩
  have hdec (x : Vec d) (u : ℤ) (g : ℕ) (w : ℤ → ShellField d) :=
    (e_g_fresh_T_shells M x u g w).1
  have hsingle (x y : Vec d) (u v r : ℤ) (hv : v ≤ u) (hy : y ∈ cube x (u - 2)) (hr : r ≤ u)
      (q : ℝ) (hq : 1 ≤ q) :=
    deletion_single_average M x y u v r hv hy q hq K γ
      (Happ γ cstar M hM hR x u r hr).1
      (fun t ↦ ((Happ γ cstar M hM hR x u r hr).2.1 t).1)
      (fun t ht ↦ (Hmoment γ cstar M hM hR x u r hr t ht q hq).2)
  have hfresh (x y : Vec d) (u v : ℤ) (hv : v ≤ u) (hy : y ∈ cube x (u - 2)) :
      Measurable[Cutoff.shellIndexSigma (Set.Ioc v u)] (freshPairMatrix M x y u v) :=
    freshPairMatrix_measurable_of_shellCoordinates M x y u v hv
      (fun _ hx ↦ (deletion_cube_margin hv hy hx).1) id _
      (fun r hr ↦ Cutoff.measurable_shellCoordinate_shellIndexSigma (Finset.mem_Ioc.1 hr))
      (hsingle x y u v u hv hy le_rfl 1 le_rfl).1 (hdec x u (u - v).toNat)
  have hfu := hfresh 0 z m L hLm hz
  have hfl := hfresh z z' L c hcL hz'
  have hsingleton (x y : Vec d) (u v : ℤ) (hvl : v < l) (hlu : l ≤ u)
      (huv : v ≤ u) (hy : y ∈ cube x (u - 2)) :
      (fun ω : ℤ → ShellField d ↦ volumeAverageMat (cube y (v - 2))
        (freshTensor M x u (u - v).toNat
          (Function.update (fun _ : ℤ ↦ ShellField.zero d) l (ω l)))) =
      (fun ω ↦ (sigmaBar M v)⁻¹ • volumeAverageMat (cube y (v - 2)) (oneShellTensor x u (ω l))) :=
    funext fun ω ↦ singleton_freshTensor_average M x y (Finset.mem_Ioc.2 ⟨hvl, hlu⟩)
      (fun _ hx ↦ (deletion_cube_margin huv hy hx).1) (ω l) (hdec x u (u - v).toNat)
  constructor
  · intro ω
    have he := topFreshProduct_sub_deleteShell M z z' m L c l hcL hLm hz hz' hcl hlm ω
    dsimp only at he
    by_cases H : L < l
    · simpa only [D, ite_eq_left H, congrFun (hsingleton 0 z m L H hlm hLm hz) ω] using he
    · simpa only [D, ite_eq_right H, congrFun (hsingleton z z' L c hcl (not_lt.mp H) hcL hz') ω] using he
  intro q hq hqp
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨haq, haqs⟩ := Ha C₀ hC₀ γ hγ (hγle.trans (min_le_right _ _))
    (hγle.trans ((min_le_left _ _).trans hγs')) p hp hrange M hM hR
    n g₀ hg₀ hg₁ k hk 0 m L c htop hmid hfine a ha b hb q hq hqp
  have hqbound : Real.sqrt q / p ≤ 2 := by
    apply (div_le_iff₀ hp0).2
    apply (sq_le_sq₀ (Real.sqrt_nonneg q) (by positivity)).mp
    rw [Real.sq_sqrt hq0.le]
    nlinarith only [hp, hqp, mul_nonneg hp0.le (sub_nonneg.2 (show 1 ≤ p by linarith))]
  have hmatrix (F : (ℤ → ShellField d) → Mat d) (hF : Measurable F)
      (hFq : eLpNorm (fun ω ↦ matrixOperatorNorm (F ω - 1))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (A * Real.sqrt (q * γ * blockLength γ))) :
      eLpNorm (fun ω ↦ matrixOperatorNorm (F ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (1 + 2 * A) := by
    have h := (eLpNorm_fresh_factor_le hF hq).trans (add_le_add le_rfl hFq)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by
      linarith only [haqs, mul_le_mul_of_nonneg_left hqbound hA.le,
        show A * Real.sqrt q / p = A * (Real.sqrt q / p) by ring]))
  have hscaled (x y : Vec d) (u v : ℤ) (hv : v ≤ u) (hy : y ∈ cube x (u - 2))
      (hvl : v < l) (hlu : l ≤ u) (hgap : l - v ≤ 3 * (J : ℤ) * blockLength γ) :
      Measurable[Cutoff.shellIndexSigma ({l} : Set ℤ)]
        (fun ω ↦ (sigmaBar M v)⁻¹ • volumeAverageMat (cube y (v - 2)) (oneShellTensor x u (ω l))) ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm ((sigmaBar M v)⁻¹ •
        volumeAverageMat (cube y (v - 2)) (oneShellTensor x u (ω l))))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (B * Real.sqrt (q * γ)) := by
    obtain ⟨hm, hqv⟩ := hsingle x y u v l hv hy hlu q hq
    have hσpos (j : ℤ) : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
    have hpos : 0 < (sigmaBar M v)⁻¹ := inv_pos.2 (hσpos v)
    have hσ := (Hσ γ hγ (hγle.trans (min_le_left _ _)) p hp hrange M hM hR
      v l (by omega) hgap).2.2
    have hscale : (sigmaBar M v)⁻¹ * (3 : ℝ) ^ (γ * l) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.2 (hσpos l).le))
        (by positivity)).trans hσ
    constructor
    · let _ : MeasurableSpace (ℤ → ShellField d) := Cutoff.shellIndexSigma ({l} : Set ℤ)
      apply measurable_pi_iff.2
      intro i
      apply measurable_pi_iff.2
      intro j
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (hm.comp (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_singleton l)))))
    · simp only [Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_smul_real, abs_of_nonneg hpos.le]
      change eLpNorm ((sigmaBar M v)⁻¹ • fun ω ↦ matrixOperatorNorm
        (volumeAverageMat (cube y (v - 2)) (oneShellTensor x u (ω l))))
        (ENNReal.ofReal q) M.P.toMeasure ≤ _
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hpos.le]
      refine (mul_le_mul' le_rfl hqv).trans ?_
      rw [← ENNReal.ofReal_mul hpos.le]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_mul hq0.le]
      dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_left hscale
        (show 0 ≤ (d : ℝ) ^ 2 * K * Real.sqrt q by positivity)]
  have HF := eLpNorm_topFreshProduct_sub_deleteShell_le_mul M z z' m L c l
    hcL hLm hz hz' hcl hlm hq0
  by_cases H : L < l
  · have hU := hfl.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl
    obtain ⟨hVμ, hVq⟩ := hscaled 0 z m L hLm hz H hlm (by omega)
    simp only [ite_eq_left H, congrFun (hsingleton 0 z m L H hlm hLm hz)] at HF
    have hi := Cutoff.indepFun_of_measurable_shellIndexSigma_of_disjoint M
      (Set.disjoint_left.mpr fun r hr hl ↦ (not_le_of_gt H) (by simpa only [Set.mem_singleton_iff.mp hl] using hr.2))
      hfl hVμ
    refine (HF hU (hVμ.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl) hi).trans ?_
    have hqT := (le_add_of_nonneg_right (zero_le)).trans
      ((le_add_of_nonneg_right (zero_le)).trans haq)
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (hmatrix _ hU hqT) hVq
  · have hU := hfu.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl
    obtain ⟨hVμ, hVq⟩ := hscaled z z' L c hcL hz' hcl (not_lt.mp H) (by omega)
    simp only [ite_eq_right H, congrFun (hsingleton z z' L c hcl (not_lt.mp H) hcL hz')] at HF
    have hi := Cutoff.indepFun_of_measurable_shellIndexSigma_of_disjoint M
      (Set.disjoint_left.mpr fun r hr hl ↦ H (by simpa only [Set.mem_singleton_iff.mp hl] using hr.1))
      hfu hVμ
    refine (HF hU (hVμ.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl) hi).trans ?_
    have hqT := (le_add_of_nonneg_left (zero_le)).trans
      ((le_add_of_nonneg_right (zero_le)).trans haq)
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (hmatrix _ hU hqT) hVq

end AZCondensed.Slopes
