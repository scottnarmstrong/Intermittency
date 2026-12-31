module

public import AZCondensed.Maximal.FunctionA.LocalFactor
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Defs.Interface.ObservationAverage
public import AZCondensed.Defs.Interface.RestrictionForcing
import AZCondensed.Maximal.FunctionA.ChildFactorization
import AZCondensed.Maximal.FunctionA2.RestrictionTests
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Local.Localized.Observation
import AZCondensed.Model.Meas.Observation
import Algsuperdiff.Section5.Support.VecGauge

/-! # Factorization and domination of a ladder child's observation -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

private theorem maximal_vector_dot {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' ξ : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (obs : Observation d n)
    (he : obs.isSome → vecNorm e' = 1) (ω : ℤ → ShellField d) :
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
        (harmonicCubeGrad M z m ω ξ) :=
  Model.observationVector_dot M n m hm z y e' hz hy hyz obs
    (fun hs ↦ by rw [← vecNorm_sq_eq_vecNormSq, he hs, one_pow]) ω ξ

private theorem maximal_child_lattice_average_nonneg {d : ℕ} (z : Vec d) (n i : ℤ)
    {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ latticeAverage z n i f :=
  div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ hf _) (by positivity)

private theorem maximal_child_lattice_average_mul {d : ℕ} (y : Vec d) (n i : ℤ)
    (a : ℝ) (f : Vec d → ℝ) :
    latticeAverage y n i (fun x ↦ a * f x) = a * latticeAverage y n i f := by
  simp_rw [latticeAverage, mul_comm a, ← finsum_mem_mul]
  ring

/-- Equation (6.23). The restriction witness bounds the observation of every normalized parent pair
by the same local child factor. -/
theorem child_observation_le_factor {d : ℕ} :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (M : ABKModel d) (cstar : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ (a b : ℕ), a < b → ∀ (z : Fin d → ℤ),
      let h := blockLength γ
      let g := ladderScale g₀ h
      let i := g a
      let j := g b
      z ∈ cellIndex d (i - 2) (j - 2) →
      let y := triadicLatticePoint (i - 2) z
      let W := cube (0 : Vec d) j
      let V := cube y i
      ∀ D : (ℤ → ShellField d) → ℝ,
      (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω ∧
        ∀ (u : H1Function W) (f : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u f →
          let ξ := affineSlope y i u.toFun
          let v := harmonicCubeFun M y i ω ξ
          let f' := restrictionForcing M i j V ω u.toFun f
          vecNorm ξ ≤ D ω ∧
          ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V f' ≤
            ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (8 * p * γ)) * D ω)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (f : VectorL2 W),
        IsNormalizedPair M j W (coeffField M.nu j ω) u f →
        (ENNReal.ofReal (observationAverage n e' obs p y i (shrinkingAverageLimit u) u.grad)) ^
          (1 / p) ≤ ENNReal.ofReal (D ω) * childObservationFactor M n e' obs p h i z ω := by
  refine child_observation_le_factor_of_inputs ?_ (affine_observation_average_bounds_of_inputs maximal_vector_dot)
  intro _ M γ cstar hM _ y z j i hz hgap ω u g hu v hv
  have hh : 0 < blockLength γ := by
    rw [← hM.1]
    exact Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) M.shellPrefix.gamma_pos
        (by linarith only [M.shellPrefix.gamma_le_quarter] : M.gamma < 1)).ne))
  exact restricted_difference_h10_equations M y z j i hz (by omega) ω u g hu v hv

/-- Proposition 6.3 (Z domination). The local factor is bounded by the normalized supremum, using
the normalized coordinate affine solutions. -/
theorem child_observation_factor_le_maximal (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n i : ℤ), n + 2 ≤ i → ∀ (p : ℝ), 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (z : Fin d → ℤ) (ω : ℤ → ShellField d),
      childObservationFactor M n e' obs p (blockLength γ) i z ω ≤
        ENNReal.ofReal C * maximalAverage M n e' obs p i z ω := by
  let : NeZero d := ⟨by omega⟩
  let s := Real.sqrt d
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  refine ⟨d * s + 2, 1 / 4, by positivity, by norm_num, le_rfl, ?_⟩
  intro γ _ _ M hM hR n i hi p hp hp' e' he' obs z ω
  have hp0 : 0 < p := by linarith
  let y := triadicLatticePoint (i - 2) z
  let V := cube y i
  let E (ξ : Vec d) := latticeAverage y n (i - 2) (fun x ↦
    |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M y i ω ξ))
      (harmonicCubeGrad M y i ω ξ)| ^ p)
  let η := fun x ↦ observationVector M n e' obs y i x ω
  let J := latticeAverage y n (i - 2) (fun x ↦ vecNorm (η x) ^ p)
  let R := maximalAverage M n e' obs p i z ω
  have hmeans (ξ : Vec d) := affine_observation_average_bounds_of_inputs maximal_vector_dot M γ cstar hM hR
    n i hi p hp hp' e' he' obs z ω ξ
  have hJ : 0 ≤ J := maximal_child_lattice_average_nonneg _ _ _ fun _ ↦
    Real.rpow_nonneg (vecNorm_nonneg _) _
  have hE (ξ : Vec d) : 0 ≤ E ξ := maximal_child_lattice_average_nonneg _ _ _ fun _ ↦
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
    have hmax := affine_solution_maximum M ω y i ξ
    have hsize := (le_max_left _ _).trans
      ((hmax.2 v hv).trans (ENNReal.ofReal_le_ofReal hmax.1))
    rw [hξ, ENNReal.ofReal_one] at hsize
    have hn : IsNormalizedPair M i V (coeffField M.nu i ω) v 0 := ⟨hw, hsize⟩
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
          rw [maximal_child_lattice_average_mul, Real.mul_rpow (by positivity)
            (maximal_child_lattice_average_nonneg _ _ _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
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

end AZCondensed.Maximal
