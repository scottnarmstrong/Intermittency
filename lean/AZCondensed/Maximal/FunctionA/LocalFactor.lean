module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.Grid.Cover
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Algsuperdiff.Section5.Support.VecGauge

/-! # Local observation factor in the maximal-function proof -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (volumeAverageVec_congr_ae)
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

noncomputable section

variable {d : ℕ}

/-- The factor Z of the proof of Proposition 6.3, formed solely from the child-cube data. -/
@[expose] def childObservationFactor (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (h i : ℤ) (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  let y := triadicLatticePoint (i - 2) z
  (ENNReal.ofReal (latticeAverage y n (i - 2)
    (fun x ↦ vecNorm (observationVector M n e' obs y i x ω) ^ p))) ^ (1 / p) +
    ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * maximalAverage M n e' obs p i z ω

private theorem factor_lattice_average_nonneg (z : Vec d) (n i : ℤ) {f : Vec d → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ latticeAverage z n i f :=
  div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ hf _) (by positivity)

private theorem factor_lattice_average_mul (y : Vec d) (n i : ℤ) (a : ℝ) (f : Vec d → ℝ) :
    latticeAverage y n i (fun x ↦ a * f x) = a * latticeAverage y n i f := by
  simp_rw [latticeAverage, mul_comm a, ← finsum_mem_mul]
  ring

/-- Realize the affine Dirichlet solution and its gradient as a weak H¹ pair. -/
theorem factor_affine_realization (M : ABKModel d) (y : Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ v : H1Function (cube y i),
      v.toFun =ᵐ[volume.restrict (cube y i)] harmonicCubeFun M y i ω ξ ∧
      v.grad =ᵐ[volume.restrict (cube y i)] harmonicCubeGrad M y i ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube y i) v
        (0 : VectorL2 (cube y i)) := by
  have := neZero_of_model M
  let V := cube y i
  let hV : IsOpen V ∧ Bornology.IsBounded V :=
    ⟨(Model.cube_isDomain y i).1, (Model.cube_isDomain y i).2.1⟩
  let a := coeffField M.nu i ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos i ω hV.2
  let w := solutionZeroTrace V hV a ha ξ 0
  obtain ⟨ψ, hψ, hψgrad⟩ := Model.exists_h10Function_of_isOpen hV.1 w
  let v := Model.dirichletAffine hV ξ + ψ.toH1Function
  have hfun : v.toFun =ᵐ[volume.restrict V] harmonicCubeFun M y i ω ξ := by
    filter_upwards [ψ.toH1Function.coeFn_toScalarL2] with x hx
    change (Model.dirichletAffine hV ξ).toFun x + ψ.toH1Function.toFun x =
      vecDot ξ x + ZeroTraceSobolev.toL2 w x
    rw [← hψ, hx]
    simp [Model.dirichletAffine, vecDot]
  have hgrad : v.grad =ᵐ[volume.restrict V] harmonicCubeGrad M y i ω ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    change (Model.dirichletAffine hV ξ).grad x + ψ.toH1Function.grad x =
      ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x
    rw [← hψgrad, h₁, h₂]
    simp [Model.dirichletAffine]
    rfl
  refine ⟨v, hfun, hgrad, fun φ ↦ ?_⟩
  have he := (eq_solution_iff V hV a ha ξ 0 w).1 rfl (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function] at he
  have htest : (fun x ↦ hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)
      =ᵐ[volume.restrict V] φ.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with x hx ht
    rw [hx, ht]
    rfl
  refine (integral_congr_ae ?_).trans (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad, htest] with x hx ht
    rw [hx, ht]
    rfl
  · filter_upwards [htest] with x hx
    rw [hx]

/-- The spatial observation average agrees on the affine solution and its H¹ realization. -/
theorem factor_affine_average_eq {M : ABKModel d} {y : Vec d} {i n : ℤ}
    (hi : n + 2 ≤ i) {e' : Vec d} (he' : vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (ω : ℤ → ShellField d) (ξ : Vec d)
    (v : H1Function (cube y i))
    (hfun : v.toFun =ᵐ[volume.restrict (cube y i)] harmonicCubeFun M y i ω ξ)
    (hgrad : v.grad =ᵐ[volume.restrict (cube y i)] harmonicCubeGrad M y i ω ξ) :
    latticeAverage y n (i - 2)
        (fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit v) v.grad| ^ p) =
      latticeAverage y n (i - 2) (fun x ↦ |observationValue n e' obs x
        (shrinkingAverageLimit (harmonicCubeFun M y i ω ξ)) (harmonicCubeGrad M y i ω ξ)| ^ p) := by
  have hV := (Model.cube_isDomain y i).1
  obtain ⟨hc, ha⟩ := harmonicCubeFun_continuousRepresentative M y i ω ξ
  have hrep : Set.EqOn (shrinkingAverageLimit v)
      (shrinkingAverageLimit (harmonicCubeFun M y i ω ξ)) (cube y i) := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hV x hx
    have hball : euclideanBall x s ⊆ cube y i := fun w hw ↦
      hsub (euclideanBall_subset_metricBall hs hw)
    exact shrinkingAverageLimit_eq_of_local hs (hc.mono hball)
      (ae_restrict_of_ae_restrict_of_subset hball (ha.trans hfun.symm))
  classical
  unfold latticeAverage
  congr 1
  apply finsum_congr
  intro b
  by_cases hb : b ∈ cellIndex d n (i - 2)
  · simp only [finsum_eq_if, ite_eq_left hb]
    let x := y + triadicLatticePoint n b
    change |observationValue n e' obs x (shrinkingAverageLimit v) v.grad| ^ p = _
    have hx : x ∈ cube y (i - 2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
      simp only [vadd_eq_add, x, neg_add_cancel_left]
      exact hb
    cases obs with
    | none =>
        have hcell : cube x n ⊆ cube y i :=
          (Prelim.cube_subset_cube_iff (by omega) x y).2 (by
            have hh := Prelim.latticePoint_margin (show n ≤ i - 2 by omega) hb
            have hpow : (3 : ℝ) ^ (i - 2) ≤ (3 : ℝ) ^ i :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            rw [show x - y = triadicLatticePoint n b by simp [x]]
            linarith only [hh, hpow])
        rw [observationValue, observationValue,
          volumeAverageVec_congr_ae (ae_restrict_of_ae_restrict_of_subset hcell hgrad)]
        rfl
    | some rv =>
        let w := x + (3 : ℝ) ^ n • rv.val.2
        have hn : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (i - 2) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hr : 0 ≤ rv.val.1 := (zpow_pos (by norm_num) _).le.trans rv.property.1.le
        have hr' : rv.val.1 ≤ (3 : ℝ) ^ n / 3 := by
          simpa only [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] using rv.property.2.1
        have hpow : (3 : ℝ) ^ i = 9 * (3 : ℝ) ^ (i - 2) := by
          rw [show i = 2 + (i - 2) by omega, zpow_add₀ (by norm_num)]
          norm_num
        have hw (l : Fin d) : |w l - y l| < (3 : ℝ) ^ (i - 2) := by
          have hυ := Prelim.mem_cube_iff_coord.1 rv.property.2.2 l
          simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hυ
          have hxl := Prelim.mem_cube_iff_coord.1 hx l
          calc
            |w l - y l| = |(x l - y l) + ((3 : ℝ) ^ n) * rv.val.2 l| := by
              congr 1
              change x l + (3 : ℝ) ^ n * rv.val.2 l - y l = _
              ring
            _ ≤ |x l - y l| + (3 : ℝ) ^ n * |rv.val.2 l| := by
              simpa only [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) n)] using
                abs_add_le (x l - y l) ((3 : ℝ) ^ n * rv.val.2 l)
            _ < _ := by
              have h := mul_le_mul_of_nonneg_left hυ.le (by positivity : 0 ≤ (3 : ℝ) ^ n)
              linarith only [h, hxl, hn]
        have hstart : w ∈ cube y i := Prelim.mem_cube_iff_coord.2 fun l ↦ by
          rw [hpow]
          linarith only [hw l, zpow_pos (by norm_num : (0 : ℝ) < 3) (i - 2)]
        have hend : w + rv.val.1 • e' ∈ cube y i := Prelim.mem_cube_iff_coord.2 fun l ↦ by
          have hel : |e' l| ≤ 1 := he' ▸ PiLp.norm_apply_le (WithLp.toLp 2 e') l
          have hadd : |rv.val.1 * e' l| ≤ rv.val.1 := by
            rw [abs_mul, abs_of_nonneg hr]
            exact mul_le_of_le_one_right hr hel
          rw [hpow]
          change |w l + rv.val.1 * e' l - y l| < _
          rw [show w l + rv.val.1 * e' l - y l = (w l - y l) + rv.val.1 * e' l by ring]
          exact (abs_add_le _ _).trans_lt (by
            linarith only [hw l, hadd, hr', hn, zpow_pos (by norm_num : (0 : ℝ) < 3) (i - 2)])
        change |(shrinkingAverageLimit v (w + rv.val.1 • e') - shrinkingAverageLimit v w) /
          rv.val.1| ^ p = _
        rw [hrep hstart, hrep hend]
        rfl
  · simp only [finsum_eq_if, ite_eq_right hb]

/-- Proposition 6.3 (Z domination). The local factor is bounded by the normalized supremum. The
affine solutions are tested with coordinate slopes scaled by the reciprocal of the square root of
the dimension. -/
theorem child_observation_factor_le_maximal_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (affine_data_bounds :
      ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
        let W := cube y j
        let F := harmonicCubeFun M y j ω ξ
        ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
          ENNReal.ofReal (Real.sqrt d * vecNorm ξ) ∧
        oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
          C * vecNorm ξ *
            min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (affine_observation_average_bounds :
      ∀ (M : ABKModel d) (γ cstar : ℝ),
        IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n j : ℤ), n + 2 ≤ j → ∀ (p : ℝ), 2 ≤ p →
        p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
        (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
        let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
        let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2)
          (fun x ↦ |observationValue n e' obs x
            (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
            (harmonicCubeGrad M y j ω ζ)| ^ p)
        let η := fun x ↦ observationVector M n e' obs y j x ω
        T ξ ^ (1 / p) =
          (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
        T ξ ^ (1 / p) ≤ vecNorm ξ *
          (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) ∧
        (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) *
          vecNorm ξ ≤ vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n i : ℤ), n + 2 ≤ i → ∀ (p : ℝ), 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (z : Fin d → ℤ) (ω : ℤ → ShellField d),
      childObservationFactor M n e' obs p (blockLength γ) i z ω ≤
        ENNReal.ofReal C * maximalAverage M n e' obs p i z ω := by
  obtain ⟨_, _, δ, hδ, hdata⟩ := affine_data_bounds
  let s := Real.sqrt d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < s := Real.sqrt_pos.2 hdpos
  refine ⟨d * s + 2, min δ (1 / 4), by positivity, by positivity, min_le_right _ _, ?_⟩
  intro γ hγ hsmall M hM hR n i hi p hp hp' e' he' obs z ω
  have hp0 : 0 < p := by linarith
  let y := triadicLatticePoint (i - 2) z
  let V := cube y i
  let E (ξ : Vec d) := latticeAverage y n (i - 2) (fun x ↦
    |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M y i ω ξ))
      (harmonicCubeGrad M y i ω ξ)| ^ p)
  let η := fun x ↦ observationVector M n e' obs y i x ω
  let J := latticeAverage y n (i - 2) (fun x ↦ vecNorm (η x) ^ p)
  let R := maximalAverage M n e' obs p i z ω
  have hmeans (ξ : Vec d) := affine_observation_average_bounds M γ cstar hM hR
    n i hi p hp hp' e' he' obs z ω ξ
  have hJ : 0 ≤ J := factor_lattice_average_nonneg _ _ _ fun _ ↦
    Real.rpow_nonneg (vecNorm_nonneg _) _
  have hE (ξ : Vec d) : 0 ≤ E ξ := factor_lattice_average_nonneg _ _ _ fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hunit (l : Fin d) : vecNorm (Pi.single l (1 : ℝ)) = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1
    rw [vecNorm_sq_eq_vecNormSq, show vecNormSq (Pi.single l (1 : ℝ)) = 1 from vecNormSq_basisVec l,
      one_pow]
  have hbasis (l : Fin d) :
      ENNReal.ofReal (E (Pi.single l 1) ^ (1 / p)) ≤ ENNReal.ofReal s * R := by
    let e : Vec d := Pi.single l 1
    let ξ := s⁻¹ • e
    have hξ : s * vecNorm ξ = 1 := by
      rw [Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_nonneg (inv_nonneg.2 hs.le),
        hunit l, mul_one, mul_inv_cancel₀ hs.ne']
    obtain ⟨v, hv, hvg, hw⟩ := factor_affine_realization M y i ω ξ
    have hsize := (hdata γ M hM hR hγ (hsmall.trans (min_le_left _ _)) y i ξ ω).1
    have hosc : oscillationScaled i V v.toFun =
        oscillationScaled i V (harmonicCubeFun M y i ω ξ) := by
      have ha : volumeAverage V v.toFun = volumeAverage V (harmonicCubeFun M y i ω ξ) := by
        unfold volumeAverage
        rw [integral_congr_ae hv]
      rw [oscillationScaled, oscillationScaled, ha]
      congr 1
      apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
    have hn : IsNormalizedPair M i V (coeffField M.nu i ω) v 0 := by
      refine ⟨hw, ?_⟩
      change ENNReal.ofReal (oscillationScaled i V (harmonicCubeFun M y i ω ξ)) +
        sizeDelta M i V (0 : Vec d → Vec d) ≤ ENNReal.ofReal (s * vecNorm ξ) at hsize
      rw [hξ, ENNReal.ofReal_one] at hsize
      rw [normalizedSize, hosc]
      have hz := Lp.coeFn_zero (Vec d) 2 (volume.restrict V)
      have hδeq : sizeDelta M i V (0 : VectorL2 V) = sizeDelta M i V 0 := by
        unfold sizeDelta holderHalfSeminorm
        simp only [show ∀ f : Vec d → Vec d, (f =ᵐ[volume.restrict V] (0 : VectorL2 V)) ↔
          (f =ᵐ[volume.restrict V] (0 : Vec d → Vec d)) from fun _ ↦
            ⟨(·.trans hz), (·.trans hz.symm)⟩]
      rw [hδeq]
      exact hsize
    have hRξ : (ENNReal.ofReal (E ξ)) ^ (1 / p) ≤ R := by
      unfold E R maximalAverage
      rw [← factor_affine_average_eq hi he' obs p ω ξ v hv hvg]
      exact le_iSup_of_le v (le_iSup_of_le (0 : VectorL2 V) (le_iSup_of_le hn le_rfl))
    have hdot (x : Vec d) : vecDot (η x) ξ = s⁻¹ * vecDot (η x) e := by
      change dotProduct (η x) (s⁻¹ • e) = s⁻¹ * dotProduct (η x) e
      rw [dotProduct_smul, smul_eq_mul]
    have hscale : E ξ ^ (1 / p) = s⁻¹ * E e ^ (1 / p) := by
      calc
        _ = (latticeAverage y n (i - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) :=
          (hmeans ξ).1
        _ = s⁻¹ * (latticeAverage y n (i - 2) (fun x ↦ |vecDot (η x) e| ^ p)) ^ (1 / p) := by
          simp_rw [hdot, abs_mul, abs_of_nonneg (inv_nonneg.2 hs.le),
            Real.mul_rpow (inv_nonneg.2 hs.le) (abs_nonneg _)]
          rw [factor_lattice_average_mul, Real.mul_rpow (by positivity)
            (factor_lattice_average_nonneg _ _ _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div, Real.rpow_rpow_inv (inv_nonneg.2 hs.le) hp0.ne']
        _ = _ := congrArg (s⁻¹ * ·) (hmeans e).1.symm
    calc
      _ = ENNReal.ofReal s * (ENNReal.ofReal (E ξ)) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (hE ξ) (by positivity), ← ENNReal.ofReal_mul hs.le,
          hscale, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hRξ
  have hsum : (ENNReal.ofReal J) ^ (1 / p) ≤ ENNReal.ofReal (d * s) * R := by
    let l : Fin d := ⟨0, by omega⟩
    let e : Vec d := Pi.single l 1
    have he : vecNorm e = 1 := hunit l
    have h : J ^ (1 / p) ≤ ∑ l : Fin d, E (Pi.single l 1) ^ (1 / p) := by
      have h := (hmeans e).2.2
      change J ^ (1 / p) * vecNorm e ≤
        vecNorm e * ∑ l : Fin d, E (Pi.single l 1) ^ (1 / p) at h
      simpa only [he, mul_one, one_mul] using h
    rw [ENNReal.ofReal_rpow_of_nonneg hJ (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ))]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (hE _) _)]
    calc
      _ ≤ ∑ _ : Fin d, ENNReal.ofReal s * R := Finset.sum_le_sum fun l _ ↦ hbasis l
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_natCast, mul_assoc]
  have hcoeff : (3 : ℝ) ^ (-(blockLength γ : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by
        have hh : 0 ≤ (blockLength γ : ℝ) := Int.cast_nonneg (Int.ceil_nonneg (by positivity))
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (by norm_num))
  change (ENNReal.ofReal J) ^ (1 / p) +
    ENNReal.ofReal (2 * (3 : ℝ) ^ (-(blockLength γ : ℝ) / 4)) * R ≤ _
  rw [ENNReal.ofReal_add (by positivity) (by norm_num), add_mul]
  exact add_le_add hsum (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)

end

end AZCondensed.Maximal
