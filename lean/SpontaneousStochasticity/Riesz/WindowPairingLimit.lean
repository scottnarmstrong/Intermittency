module

public import SpontaneousStochasticity.Riesz.BoxOrbit
public import SpontaneousStochasticity.Riesz.HorizontalProjection
import SpontaneousStochasticity.Riesz.BoxShellError

/-! # Limit of normalized window pairings -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization TranslationSpectral Filter
open scoped ENNReal ComplexInnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem inner_rieszBoxOrbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (f g : H) :
    inner ℂ (rieszBoxOrbit U hcont R hR n hn f) (rieszBoxOrbit U hcont R hR n hn g) =
      (volume (rieszAnisotropicBox R hR n hn)).toReal • inner ℂ f g := by
  let s := rieszAnisotropicBox R hR n hn
  have hs := measurableSet_rieszAnisotropicBox R hR n hn
  let χ := s.indicator (fun _ => (1 : ℂ))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr (volume_rieszAnisotropicBox_ne_top R hR n hn))
  rw [L2.inner_def]
  have hi : (∫ x, s.indicator (fun _ => inner ℂ f g) x) = (volume s).toReal • inner ℂ f g := by
    rw [integral_indicator hs, setIntegral_const, measureReal_def]
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [ae_rieszWindowedOrbit U f (hcont f) χ h₂,
    ae_rieszWindowedOrbit U g (hcont g) χ h₂] with x hf hg
  change inner ℂ (rieszWindowedOrbit U f (hcont f) χ h₂ x)
    (rieszWindowedOrbit U g (hcont g) χ h₂ x) = _
  rw [hf, hg]
  by_cases hx : x ∈ s
  · rw [show χ x = 1 from Set.indicator_of_mem hx _, one_smul, one_smul, Set.indicator_of_mem hx,
      LinearIsometryEquiv.inner_map_map]
  · rw [show χ x = 0 from Set.indicator_of_notMem hx _, zero_smul, zero_smul, Set.indicator_of_notMem hx,
      inner_zero_left]

private theorem rieszBoxOrbit_sum
    (hP : ShellLaw d gamma cstar P)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (a : Fin d → Lp ℂ 2 P.toMeasure) :
    rieszBoxOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP)
        R hR n hn (∑ j, a j) =
      ∑ j, rieszBoxOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP)
        R hR n hn (a j) := by
  let W := rieszBoxOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP) R hR n hn
  have h₀ : W 0 = 0 := by
    have h := rieszBoxOrbit_add (shellEuclideanTranslation hP)
      (continuous_shellEuclideanTranslation hP) R hR n hn 0 0
    change W (0 + 0) = W 0 + W 0 at h
    rw [add_zero] at h
    exact left_eq_add.mp h
  have h : ∀ J : Finset (Fin d), W (∑ j ∈ J, a j) = ∑ j ∈ J, W (a j) := by
    intro J
    classical
    induction J using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, h₀]
    | insert j J hj hJ =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (rieszBoxOrbit_add (shellEuclideanTranslation hP)
        (continuous_shellEuclideanTranslation hP) R hR n hn _ _).trans (congrArg (W (a j) + ·) hJ)
  exact h Finset.univ

/-- The windowed Euclidean pairing, divided by the spatial volume. -/
@[expose] noncomputable def rieszNormalizedBoxPairing (hP : ShellLaw d gamma cstar P)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) : ℝ :=
  let W := rieszBoxOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP) R hR n hn
  (∑ i : Fin d, inner ℂ (W (rieszComplexCoordinate i G))
    (∑ j : Fin d, rieszSpatialGradientEntry i j (W (rieszComplexCoordinate j F)))).re /
      (volume (rieszAnisotropicBox R hR n hn)).toReal

private theorem riesz_re_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have he : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K x).trans (Complex.ofReal_pow ‖x‖ 2).symm
  rw [he, Complex.ofReal_re]

private theorem abs_normalizedPairing_sub_le (hP : ShellLaw d gamma cstar P)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) :
    let V := (volume (rieszAnisotropicBox R hR n hn)).toReal
    |rieszNormalizedBoxPairing hP R hR n hn F G - inner ℝ G (rieszStationaryMultiplier hP F)| ≤
      ∑ i : Fin d, ‖rieszComplexCoordinate i G‖ *
        ‖(Real.sqrt V)⁻¹ • (∑ j : Fin d, rieszBoxEntryError (shellEuclideanTranslation hP)
          (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
          (continuous_shellEuclideanTranslation hP) R hR n hn i j (rieszComplexCoordinate j F))‖ := by
  dsimp only
  let V := (volume (rieszAnisotropicBox R hR n hn)).toReal
  let W := rieszBoxOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP) R hR n hn
  let c := (Real.sqrt V)⁻¹
  have hV : 0 < V := ENNReal.toReal_pos (volume_rieszAnisotropicBox_pos R hR n hn).ne'
    (volume_rieszAnisotropicBox_ne_top R hR n hn)
  have hc : c ^ 2 = V⁻¹ := by rw [show c = (Real.sqrt V)⁻¹ from rfl, inv_pow, Real.sq_sqrt hV.le]
  let Fᵢ (i : Fin d) := rieszComplexCoordinate i F
  let Gᵢ (i : Fin d) := rieszComplexCoordinate i G
  let PF := shellGradientMultiplier hP Fᵢ
  let Eᵢ (i : Fin d) := ∑ j : Fin d, rieszBoxEntryError (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) R hR n hn i j (Fᵢ j)
  have hE (i : Fin d) : Eᵢ i =
      (∑ j, rieszSpatialGradientEntry i j (W (Fᵢ j))) - W (PF i) := by
    simp only [Eᵢ, rieszBoxEntryError, Finset.sum_sub_distrib, PF, shellGradientMultiplier,
      LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearMap.proj_apply, W, rieszBoxOrbit_sum]
  have hW (i : Fin d) : inner ℂ (W (Gᵢ i)) (W (PF i)) = V • inner ℂ (Gᵢ i) (PF i) :=
    inner_rieszBoxOrbit _ _ R hR n hn _ _
  have hx (i : Fin d) :
      inner ℂ (c • W (Gᵢ i)) (c • Eᵢ i) =
        V⁻¹ • inner ℂ (W (Gᵢ i)) (∑ j, rieszSpatialGradientEntry i j (W (Fᵢ j))) -
          inner ℂ (Gᵢ i) (PF i) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c (W (Gᵢ i)),
      RCLike.real_smul_eq_coe_smul (K := ℂ) c (Eᵢ i), inner_smul_real_left, inner_smul_real_right,
      smul_smul, ← pow_two, hc, hE, inner_sub_right, smul_sub, hW,
      smul_smul, inv_mul_cancel₀ hV.ne', one_smul]
  have hxsum :
      (∑ i : Fin d, inner ℂ (c • W (Gᵢ i)) (c • Eᵢ i)).re =
        rieszNormalizedBoxPairing hP R hR n hn F G - inner ℝ G (rieszStationaryMultiplier hP F) := by
    simp only [hx, Finset.sum_sub_distrib]
    rw [← Finset.smul_sum, Complex.sub_re, ← inner_rieszRealVector G PF]
    congr 1
    let z := ∑ i : Fin d, inner ℂ (W (Gᵢ i))
      (∑ j, rieszSpatialGradientEntry i j (W (Fᵢ j)))
    change Complex.reCLM (V⁻¹ • z) = z.re / V
    rw [map_smul]
    exact (mul_comm V⁻¹ z.re).trans (div_eq_mul_inv _ _).symm
  have hnorm (i : Fin d) : ‖c • W (Gᵢ i)‖ = ‖Gᵢ i‖ := by
    have hWsq : ‖W (Gᵢ i)‖ ^ 2 = V * ‖Gᵢ i‖ ^ 2 := by
      -- The same window identity applies to the self-pairing.
      have hi := congrArg Complex.re (inner_rieszBoxOrbit (shellEuclideanTranslation hP)
        (continuous_shellEuclideanTranslation hP) R hR n hn (Gᵢ i) (Gᵢ i))
      change (inner ℂ (W (Gᵢ i)) (W (Gᵢ i))).re =
        (V • inner ℂ (Gᵢ i) (Gᵢ i)).re at hi
      have hre (z : ℂ) : (V • z).re = V * z.re := Complex.reCLM.map_smul V z
      rwa [hre, riesz_re_inner_self, riesz_re_inner_self] at hi
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, hc, hWsq,
      ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  rw [← hxsum]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  exact (norm_inner_le_norm _ _).trans_eq (congrArg (· * ‖c • Eᵢ i‖) (hnorm i))

/-- The volume-normalized Euclidean projection pairings converge to the
stationary projection pairing along expanding source boxes. -/
theorem exists_tendsto_rieszNormalizedBoxPairing (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) :
    ∃ n : EuclideanSpace ℝ (Fin d), ∃ hn : ‖n‖ = 1,
      Tendsto (fun k : ℕ => rieszNormalizedBoxPairing hP (k + 1 : ℝ) (by positivity) n hn F G)
        atTop (𝓝 (inner ℝ G (rieszStationaryMultiplier hP F))) := by
  obtain ⟨n, hn, _, h⟩ := tendsto_rieszBoxEntryError_sum_shell hd hP F
  let R (k : ℕ) : ℝ := k + 1
  have hR (k : ℕ) : R k ≠ 0 := by dsimp [R]; positivity
  have hlim : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨n, hn, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := tendsto_finsetSum (s := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => ((h R hR hlim i).norm).const_mul ‖rieszComplexCoordinate i G‖)
  simp only [norm_zero, mul_zero, Finset.sum_const_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun k => abs_normalizedPairing_sub_le hP (R k) (hR k) n hn F G) ht

end SpontaneousStochasticity.Riesz
