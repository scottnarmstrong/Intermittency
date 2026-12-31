module

public import AZCondensed.Slopes.SecondRemainder.Geometry
public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.harmonicCubeFun
import AZCondensed.Slopes.SecondRemainder.PairAlgebra
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Slopes.SecondRemainder.Expectation

/-! The second moment of the normalized fine observation weight. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem tilt_vecNorm_basis (i : Fin d) : Book.Ch02.vecNorm (Pi.single i (1 : ℝ)) = 1 := by
  apply (sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) zero_le_one).1
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq]
  simp [vecNormSq, vecDot, Pi.single_apply]

private theorem tilt_affine_le_maximal (M : ABKModel d) (n c : ℤ)
    (hc : n + 2 ≤ c) (a : Fin d → ℤ) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let z : Vec d := (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ)
    let W := cube z c
    let F := harmonicCubeFun M z c ω ξ
    let G := harmonicCubeGrad M z c ω ξ
    ENNReal.ofReal (oscillationScaled c W F) + sizeDelta M c W 0 ≤ 1 →
    (ENNReal.ofReal (latticeAverage z n (c - 2) fun y ↦
      |observationValue n e' obs y (shrinkingAverageLimit F) G| ^ p)) ^ (1 / p) ≤
      maximalAverage M n e' obs p c a ω := by
  intro z W F G hb
  obtain ⟨u, huf, hug, hu⟩ := exists_harmonicCube_pair M z c ω ξ
  have hn : IsNormalizedPair M c W (coeffField M.nu c ω) u 0 := by
    refine ⟨hu, ?_⟩
    rwa [normalizedSize, pair_oscillationScaled_congr c huf,
      pair_sizeDelta_congr M c (Lp.coeFn_zero (Vec d) 2 (volume.restrict W))]
  obtain ⟨hcont, hrep⟩ := harmonicCubeFun_continuousRepresentative M z c ω ξ
  have heq : latticeAverage z n (c - 2) (fun y ↦
      |observationValue n e' obs y (shrinkingAverageLimit F) G| ^ p) =
      latticeAverage z n (c - 2) (fun y ↦
      |observationValue n e' obs y (shrinkingAverageLimit u.toFun) u.grad| ^ p) := by
    unfold latticeAverage
    refine congrArg (· / _) (finsum_mem_congr rfl fun b hb ↦ ?_)
    let y := z + (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)
    have hy : y ∈ cube z (c - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
    have H := observationValue_eq_of_representatives hc hy he' obs hcont
      (hrep.trans huf.symm) hug
    change |observationValue n e' obs y (shrinkingAverageLimit F) G| ^ p =
      |observationValue n e' obs y (shrinkingAverageLimit u.toFun) u.grad| ^ p
    rw [H]
  rw [heq, maximalAverage]
  exact le_iSup_of_le u (le_iSup_of_le 0 (le_iSup_of_le hn le_rfl))

private theorem tilt_coordinate_root_smul {z : Vec d} {n c : ℤ}
    (η : Vec d → Vec d) (ξ : Vec d) {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    (latticeAverage z n (c - 2) (fun x ↦ |vecDot (η x) (t • ξ)| ^ p)) ^ (1 / p) =
      t * (latticeAverage z n (c - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) := by
  have heq (x : Vec d) : |vecDot (η x) (t • ξ)| ^ p = t ^ p * |vecDot (η x) ξ| ^ p := by
    change |dotProduct (η x) (t • ξ)| ^ p = _
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _), vecDot, dotProduct]
  rw [show latticeAverage z n (c - 2) (fun x ↦ |vecDot (η x) (t • ξ)| ^ p) =
      t ^ p * latticeAverage z n (c - 2) (fun x ↦ |vecDot (η x) ξ| ^ p) by
        unfold latticeAverage
        simp only [heq]
        rw [← mul_finsum_mem, mul_div_assoc]]
  rw [Real.mul_rpow (Real.rpow_nonneg ht _) (observation_latticeAverage_nonneg
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)), ← Real.rpow_mul ht,
    mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem tilt_secondMoment_of_root_bound (M : ABKModel d) (n c : ℤ)
    (e' : Vec d) (obs : Observation d n) (p : ℝ) (hp : 0 < p)
    (z : Vec d) (R : (ℤ → ShellField d) → ℝ≥0∞) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (hpos : 0 < observationMoment M n e' obs p c 0)
    (hfin : observationMoment M n e' obs p c 0 < ⊤)
    (hA : ∀ ω, (ENNReal.ofReal (latticeAverage z n (c - 2) (fun y ↦
        Book.Ch02.vecNorm (observationVector M n e' obs z c y ω) ^ p))) ^ (1 / p) ≤
      ENNReal.ofReal K * R ω)
    (hR : (∫⁻ ω, R ω ^ (2 * p) ∂M.P.toMeasure) ^ (1 / (2 * p)) ≤
      ENNReal.ofReal C * (observationMoment M n e' obs p c 0) ^ (1 / p)) :
    (∫⁻ ω, ENNReal.ofReal (observationTilt M n e' obs p z c ω) ^ (2 : ℕ) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (((K * C) ^ (2 : ℕ)) ^ p) := by
  let S := observationMoment M n e' obs p c 0
  let F (ω : ℤ → ShellField d) := ENNReal.ofReal (latticeAverage z n (c - 2) (fun y ↦
    Book.Ch02.vecNorm (observationVector M n e' obs z c y ω) ^ p))
  have hs : 0 < S.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hs0 : S ≠ 0 := hpos.ne'
  have hsTop : S ≠ ⊤ := hfin.ne
  have hm : 1 / p * (2 * p) = 2 := by field_simp
  have H (ω : ℤ → ShellField d) :
      F ω ^ (2 : ℕ) ≤ ENNReal.ofReal K ^ (2 * p) * R ω ^ (2 * p) := by
    have h := ENNReal.rpow_le_rpow (hA ω) (by positivity : 0 ≤ 2 * p)
    simpa only [← ENNReal.rpow_mul, hm, ENNReal.rpow_two,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 2 * p)] using h
  have hR' := ENNReal.rpow_le_rpow hR (by positivity : 0 ≤ 2 * p)
  rw [one_div, ENNReal.rpow_inv_rpow (by positivity : (2 * p) ≠ 0),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hm,
    ENNReal.rpow_two] at hR'
  have hZ (ω : ℤ → ShellField d) :
      ENNReal.ofReal (observationTilt M n e' obs p z c ω) ^ (2 : ℕ) =
        (S ^ (2 : ℕ))⁻¹ * F ω ^ (2 : ℕ) := by
    change ENNReal.ofReal (_ / S.toReal) ^ (2 : ℕ) = _
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_toReal hsTop, div_eq_mul_inv, mul_pow,
      ENNReal.inv_pow, mul_comm]
  simp only [hZ]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hs0))]
  calc
    _ ≤ (S ^ (2 : ℕ))⁻¹ * (ENNReal.ofReal K ^ (2 * p) * (∫⁻ ω, R ω ^ (2 * p) ∂M.P.toMeasure)) := by
      rw [← lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)]
      exact mul_le_mul_right (lintegral_mono H) _
    _ ≤ (S ^ (2 : ℕ))⁻¹ * (ENNReal.ofReal K ^ (2 * p) * (ENNReal.ofReal C ^ (2 * p) * S ^ (2 : ℕ))) :=
      mul_le_mul_right (mul_le_mul_right hR' _) _
    _ = _ := by
      rw [show ((S ^ (2 : ℕ))⁻¹ * (ENNReal.ofReal K ^ (2 * p) * (ENNReal.ofReal C ^ (2 * p) * S ^ (2 : ℕ)))) =
        ((S ^ (2 : ℕ))⁻¹ * S ^ (2 : ℕ)) * (ENNReal.ofReal K ^ (2 * p) * ENNReal.ofReal C ^ (2 * p)) by ring,
        ENNReal.inv_mul_cancel (pow_ne_zero _ hs0) (ENNReal.pow_ne_top hsTop), one_mul,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul hK,
        ← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp.le,
        ENNReal.ofReal_pow (mul_nonneg hK hC.le), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]

/-- Equation (8.15). The fine observation weight has second moment at most `C^p` under the history. -/
theorem observationTilt_secondMoment_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (e_max_elementary_means :
      let observationAverage := fun (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) ↦
        latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)
      ∀ (M : ABKModel d) (γ cstar : ℝ)
        (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
        (n j : ℤ) (_hj : n + 2 ≤ j) (p : ℝ) (_hp : 2 ≤ p)
        (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
        (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
        (obs : Observation d n) (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
        let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
        let T := fun ζ : Vec d ↦ observationAverage n e' obs p y j
          (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
          (harmonicCubeGrad M y j ω ζ)
        let η := fun x ↦ observationVector M n e' obs y j x ω
        T ξ ^ (1 / p) =
          (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
        T ξ ^ (1 / p) ≤ Book.Ch02.vecNorm ξ *
          (latticeAverage y n (j - 2) (fun x ↦ Book.Ch02.vecNorm (η x) ^ p)) ^ (1 / p) ∧
        (latticeAverage y n (j - 2) (fun x ↦ Book.Ch02.vecNorm (η x) ^ p)) ^ (1 / p) *
          Book.Ch02.vecNorm ξ ≤
          Book.Ch02.vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p))
    (l_max_elementary :
      ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
        let W := cube y j
        let F := harmonicCubeFun M y j ω ξ
        ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
          ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
        oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
          C * Book.Ch02.vecNorm ξ *
            min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (e_max_spatial :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p)))
    (p_second_remainder_spatial_premise : ∀ {S : ℤ → ℝ≥0∞} {n g₀ h : ℤ} {J k : ℕ}
      (_hh : 1 ≤ h) (_hg₀ : n + 2 ≤ g₀) (_hg₁ : g₀ ≤ n + h + 1)
      (_hJ : 64 ≤ J) (_hk : 3 * J ≤ k)
      (_history : maximalHistory S n g₀ h (k - 1))
      {c : ℤ} (_hc : c ∈ (threeScaleLadder n g₀ h J k).drop 2),
      ∃ b₀ : ℤ, ∃ b : ℕ, n + 2 ≤ b₀ ∧ b₀ ≤ n + h + 1 ∧ c = ladderScale b₀ h b ∧
        maximalHistory S n b₀ h b) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (J k : ℕ), 64 ≤ J → 3 * J ≤ k →
      ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
        (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
        (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ (obs : Observation d n),
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ (blockLength γ) (k - 1) →
      ∀ a : Fin d → ℤ,
      let z : Vec d := (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ)
      (∫⁻ ω, (ENNReal.ofReal (observationTilt M n e' obs p z c ω)) ^ (2 : ℕ) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) := by
  obtain ⟨_, _, γ₁, hγ₁, haff⟩ := l_max_elementary
  obtain ⟨C, γ₂, hC, hγ₂, hγ₂max, hspatial⟩ := e_max_spatial
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let K := (d : ℝ) * Real.sqrt d
  have hK : 0 < K := mul_pos hd₀ (Real.sqrt_pos.2 hd₀)
  refine ⟨(K * C) ^ (2 : ℕ), by positivity,
    min γ₁ (min γ₂ (1 / 4)), lt_min hγ₁ (lt_min hγ₂ (by norm_num)), ?_⟩
  intro γ M hM hR hγ hsmall p hp hpmax J k hJ hk n g₀ m L c hg₀ hg₁ htriple
    e' he' obs S hist a z
  have : NeZero d := neZero_of_model M
  have hγ₂' := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₄ := hγ₂'.trans hγ₂max
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  obtain ⟨i, _, _, hthird⟩ := htriple
  obtain ⟨hc, hpos, hfin⟩ := threeScaleLadder_moment_pos_finite hh hg₁ hJ hthird hist
  have hdrop : c ∈ (threeScaleLadder n g₀ (blockLength γ) J k).drop 2 :=
    List.mem_of_getElem? (by simpa only [List.getElem?_drop, Nat.add_comm] using hthird)
  obtain ⟨b₀, b, hb₀, hb₁, hcb, hhist⟩ :=
    p_second_remainder_spatial_premise (by omega) hg₀ hg₁ hJ hk hist hdrop
  have hp₀ : 0 < p := by linarith only [hp]
  let R := maximalAverage M n e' obs p c a
  obtain ⟨hpγ, hsqrt⟩ := Maximal.order_range_bounds hγ hγ₄ hp hpmax
  have horders := hspatial γ hγ hγ₂' p hp
    (by simpa only [neg_div] using hpmax) (by simpa only [neg_div] using hpγ)
    hsqrt M hM hR n e' he' obs b₀ hb₀ hb₁ b
  have hRbound := ((horders.2.2 hhist) a (fun _ ↦ 1) aemeasurable_const
    (ae_of_all _ fun _ ↦ zero_le_one)).2
  rw [← hcb] at hRbound
  have hμ : M.P.toMeasure.completion Set.univ = 1 := by
    change M.P.toMeasure Set.univ = 1
    exact measure_univ
  simp only [ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, hμ, one_mul, mul_one] at hRbound
  have hRbound' : (∫⁻ ω, R ω ^ (2 * p) ∂M.P.toMeasure.completion) ^
      (1 / (2 * p)) ≤ ENNReal.ofReal C * S c ^ (1 / p) := hRbound
  have he := remainder_lintegral_completion_eq M.P.toMeasure (fun ω ↦ R ω ^ (2 * p))
  have hRbound'' : (∫⁻ ω, R ω ^ (2 * p) ∂M.P.toMeasure) ^
      (1 / (2 * p)) ≤ ENNReal.ofReal C * S c ^ (1 / p) := by
    rw [← he]
    exact hRbound' 
  refine tilt_secondMoment_of_root_bound M n c e' obs p hp₀ z R hK.le hC₀ hpos hfin ?_ hRbound''
  intro ω
  let T (ξ : Vec d) := latticeAverage z n (c - 2) fun y ↦
    |observationValue n e' obs y (shrinkingAverageLimit (harmonicCubeFun M z c ω ξ))
      (harmonicCubeGrad M z c ω ξ)| ^ p
  let η (x : Vec d) := observationVector M n e' obs z c x ω
  let F := latticeAverage z n (c - 2) (fun y ↦ Book.Ch02.vecNorm (η y) ^ p)
  have hF : 0 ≤ F := observation_latticeAverage_nonneg fun _ ↦
    Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have hT (ξ : Vec d) : 0 ≤ T ξ := observation_latticeAverage_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  let means := e_max_elementary_means M γ cstar hM hR n c hc p hp hpmax e' he' obs a ω
  have hsum : F ^ (1 / p) ≤ ∑ j : Fin d, T (Pi.single j 1) ^ (1 / p) := by
    simpa only [tilt_vecNorm_basis, mul_one, one_mul] using (means (Pi.single (0 : Fin d) 1)).2.2
  let t := (Real.sqrt d)⁻¹
  have ht : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hd₀)
  have hcoord (i : Fin d) : ENNReal.ofReal (T (Pi.single i 1) ^ (1 / p)) ≤
      ENNReal.ofReal (Real.sqrt d) * R ω := by
    let v : Vec d := Pi.single i 1
    have hv : Book.Ch02.vecNorm (t • v) = t := by
      unfold Book.Ch02.vecNorm
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht.le]
      change t * Book.Ch02.vecNorm (Pi.single i (1 : ℝ)) = t
      rw [tilt_vecNorm_basis, mul_one]
    have hnorm := (haff γ M hM hR hγ (hsmall.trans (min_le_left _ _)) z c (t • v) ω).1
    rw [hv, mul_inv_cancel₀ (Real.sqrt_pos.2 hd₀).ne', ENNReal.ofReal_one] at hnorm
    have hRω := tilt_affine_le_maximal M n c hc a e' he' obs p ω (t • v) hnorm
    change (ENNReal.ofReal (T (t • v))) ^ (1 / p) ≤ R ω at hRω
    have htT : T (t • v) ^ (1 / p) = t * T v ^ (1 / p) := by
      rw [(means (t • v)).1, (means v).1]
      exact tilt_coordinate_root_smul η v hp₀ ht.le
    rw [ENNReal.ofReal_rpow_of_nonneg (hT _) (by positivity), htT, ENNReal.ofReal_mul ht.le] at hRω
    refine le_of_eq_of_le ?_ (mul_le_mul_right hRω (ENNReal.ofReal (Real.sqrt d)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      mul_inv_cancel₀ (Real.sqrt_pos.2 hd₀).ne', ENNReal.ofReal_one, one_mul]
  change (ENNReal.ofReal F) ^ (1 / p) ≤ ENNReal.ofReal K * R ω
  rw [ENNReal.ofReal_rpow_of_nonneg hF (by positivity)]
  calc
    _ ≤ ENNReal.ofReal (∑ j : Fin d, T (Pi.single j 1) ^ (1 / p)) := ENNReal.ofReal_le_ofReal hsum
    _ = ∑ j : Fin d, ENNReal.ofReal (T (Pi.single j 1) ^ (1 / p)) :=
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Real.rpow_nonneg (hT _) _
    _ ≤ ∑ _ : Fin d, ENNReal.ofReal (Real.sqrt d) * R ω := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ENNReal.ofReal K * R ω := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc, K]
      rw [ENNReal.ofReal_mul hd₀.le, ENNReal.ofReal_natCast]

end

end AZCondensed.Slopes
