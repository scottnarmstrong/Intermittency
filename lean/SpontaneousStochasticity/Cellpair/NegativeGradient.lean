module

public import SpontaneousStochasticity.Cellpair.FractionalTest
import SpontaneousStochasticity.Cellpair.SchwartzParts
import SpontaneousStochasticity.Fractional.FrozenDuality

/-! # The negative Sobolev norm of the zero-extended cell gradient -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace Fractional
open scoped ENNReal SchwartzMap

private theorem cellpair_zero_hasSobolevNormLE (d : ℕ) (θ : ℝ) :
    HasSobolevNormLE θ (0 : Vec d → ℝ) 0 := by
  let X := EuclideanSpace ℝ (Fin d)
  have hz : Lp.toTemperedDistribution (0 : Lp ℂ 2 (volume : Measure X)) = 0 := by
    change Lp.toTemperedDistributionCLM ℂ (volume : Measure X) 2 0 = 0
    exact map_zero _
  refine ⟨0, 0, ?_, by rw [hz, map_zero], norm_zero.le⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x hx
  have hh : (0 : Lp ℂ 2 (volume : Measure X)) x = 0 := hx
  simpa only [Pi.zero_apply, Complex.ofReal_zero] using hh

private theorem cellpair_axis_test {d : ℕ} (i : Fin d) (f : Vec d → ℝ) (hf : MemLp f 2 volume)
    {θ C : ℝ} (hC : 0 ≤ C) (h : HasSobolevNormLE θ f C) :
    let G (x : Vec d) := f x • basisVec i
    let B (j : Fin d) := if i = j then C else 0
    MemLp G 2 volume ∧ (∀ j, HasSobolevNormLE θ (fun x => G x j) (B j)) ∧
      Real.sqrt (∑ j, (B j) ^ 2) = C := by
  classical
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℝ (basisVec i)).comp_memLp' hf, ?_, ?_⟩
  · intro j
    by_cases hij : i = j
    · subst j
      simpa [Pi.smul_apply, smul_eq_mul, basisVec_apply] using h
    · have hB : (if i = j then C else 0) = 0 := ite_eq_right hij
      have hzero : (fun x : Vec d => (f x • basisVec i) j) = 0 := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul, basisVec_apply, Ne.symm hij]
      change HasSobolevNormLE θ (fun x : Vec d => (f x • basisVec i) j) (if i = j then C else 0)
      rw [hB, hzero]
      exact cellpair_zero_hasSobolevNormLE d θ
  · dsimp only
    rw [Finset.sum_eq_single i]
    · simp [Real.sqrt_sq hC]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- All components of the zero-extended gradient satisfy the negative
Fourier Sobolev estimate. The supplied bounds have Euclidean square sum
controlled by a constant fixed before the coefficient and data. -/
theorem exists_cellpair_gradient_negative_sobolev_le {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {a θ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hθ : a / 2 < θ) (hθ' : θ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {gamma : ℝ}
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
      (ν : {v : ℝ // 0 < v}) (reverse : Bool) {K : ℝ} (_ : 1 ≤ K)
      (_ : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
          K * cubeScaleFactor R ^ (-a))
      (v : H1Function (openCubeSet Q))
      (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))),
      let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
      ∃ C : Fin d → ℝ, (∀ i, HasSobolevNormLE (-θ)
          ((openCubeSet Q).indicator (fun x => v.grad x i)) (C i)) ∧
        Real.sqrt (∑ i, (C i) ^ 2) ≤ B *
          (Real.sqrt K * Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
            (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
            K * Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)) := by
  obtain ⟨B, hB, htest⟩ := exists_abs_integral_cellpair_gradient_fractional_le Q ha ha' hθ hθ'
  obtain ⟨J, hJ, hparts⟩ := exists_cellpair_schwartz_parts_sobolev_le d (by linarith : 0 < θ) hθ'
  let A := 2 * B * J
  have hA : 0 ≤ A := by positivity
  refine ⟨Real.sqrt (d : ℝ) * A, mul_nonneg (Real.sqrt_nonneg _) hA, ?_⟩
  intro gamma hgamma k ν reverse K hK hcost v j
  let U := openCubeSet Q
  let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let E := Real.sqrt K * Real.sqrt (∫ x in U, doubledBlockPairingIntegrand (cubeDomain Q)
    (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
      K * Real.sqrt (∫ x in U, (j.1.2 x) ^ 2)
  have hE : 0 ≤ E := by positivity [zero_le_one.trans hK]
  refine ⟨fun _ => A * E, ?_, ?_⟩
  · intro i
    let X := EuclideanSpace ℝ (Fin d)
    let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
    let f : Vec d → ℝ := U.indicator (fun x => v.grad x i)
    have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict (measurableSet_openCubeSet Q)).mpr
      (v.gradMemL2 i)
    apply (hasSobolevNormLE_negative_iff_schwartz_pairing θ hf (mul_nonneg hA hE)).mpr
    intro φ
    let ψ := SchwartzMap.fourierMultiplierCLM ℂ
      (fun y : X => Complex.ofReal ((1 + ‖y‖ ^ 2) ^ (θ / 2))) φ
    let M := ‖ψ.toLp 2 volume‖
    let I := ∫ y : X, φ y • Complex.ofReal (f (e y))
    have hI : Integrable (fun y : X => φ y • Complex.ofReal (f (e y))) volume := by
      change Integrable ((⇑φ) * fun y : X => Complex.ofReal (f (e y))) volume
      exact (φ.memLp 2 volume).integrable_mul (hf.comp_measurePreserving he).ofReal
    have hpart (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) : |L I| ≤ B * E * (J * M) := by
      let g (x : Vec d) := L (φ (WithLp.toLp 2 x))
      let G (x : Vec d) := g x • basisVec i
      let C (j : Fin d) := if i = j then J * M else 0
      obtain ⟨hg, hs⟩ := hparts φ L hL
      obtain ⟨hG, hC, hsum⟩ := cellpair_axis_test i g hg (mul_nonneg hJ (norm_nonneg _)) hs
      have hb := htest hgamma k ν reverse hK hcost v j G hG C hC
      rw [hsum] at hb
      have hp (x : Vec d) : vecDot (v.grad x) (G x) = g x * v.grad x i := by
        unfold vecDot
        simp only [G, Pi.smul_apply, smul_eq_mul, basisVec_apply]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro l _ hl
          simp [hl]
        · simp
      simp_rw [hp] at hb
      have hIeq : L I = ∫ x in U, g x * v.grad x i := by
        dsimp only [I]
        rw [← L.integral_comp_comm hI]
        have hl (x : X) : L (φ x • Complex.ofReal (f (e x))) = g (e x) * f (e x) := by
          rw [smul_eq_mul, mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
          rfl
        change (∫ y : X, L (φ y • Complex.ofReal (f (e y)))) = _
        simp_rw [hl]
        rw [he.integral_comp' (fun x => g x * f x)]
        change (∫ x, g x * U.indicator (fun y => v.grad y i) x) = _
        rw [← integral_indicator (measurableSet_openCubeSet Q)]
        apply integral_congr_ae
        filter_upwards with x
        change g x * U.indicator (fun y => v.grad y i) x =
          U.indicator (fun y => g y * v.grad y i) x
        by_cases hx : x ∈ U <;> simp [hx]
      rw [hIeq]
      exact hb
    change ‖I‖ ≤ A * E * M
    have hRe := hpart Complex.reCLM (fun z => Complex.abs_re_le_norm z)
    have hIm := hpart Complex.imCLM (fun z => Complex.abs_im_le_norm z)
    exact (Complex.norm_le_abs_re_add_abs_im I).trans
      ((add_le_add hRe hIm).trans_eq (by dsimp only [A]; ring))
  · change Real.sqrt (∑ _ : Fin d, (A * E) ^ 2) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (mul_nonneg hA hE)]
    exact le_of_eq (by ring)

end SpontaneousStochasticity.Cellpair
