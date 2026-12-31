module

public import SpontaneousStochasticity.Energy.GoodRadial
public import SpontaneousStochasticity.Energy.CommutatorKernel
public import SpontaneousStochasticity.Energy.FluxDecomposition
import SpontaneousStochasticity.Energy.UpperDerivative
import SpontaneousStochasticity.Energy.ParentEnergy
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The untruncated flux residual on a good cube -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Radial
open Interfaces.Compare Interfaces.Energygood Interfaces.Blocksetup Interfaces.Energy
open scoped ENNReal Convolution Matrix.Norms.Elementwise

/-- On the regular event, the two local terms in the actual residual are
both bounded by the tolerance times the energy on the common outer cube. -/
theorem block_good_flux (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ)
      (_hh0 : 0 ≤ h0) (_hh : h0 ≤ h) (ω : OmegaReg d γ) (adjoint : Bool),
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω.1
      let A := fun x => comparisonOrient adjoint
        (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x)
      let A0 := fun x => comparisonOrient adjoint
        (ν.1 • (1 : Mat d) + Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω.1 x)
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
      ∀ (w : H1Function Q) (v : H1Function V) (wstar : H1Function U),
      w.grad = wstar.grad → v.grad = wstar.grad →
      ∀ {η L : ℝ}, 0 < η → η ≤ 1 → 0 ≤ L →
      let D := blockNormalizedEnergy ν σ U wstar.grad
      (∀ x ∈ V, (blockLocalSkew m ω.1).1 x = Blocks.retainedShellSum m ∅ ∅ ω.1 x) →
      blockLocalDefect ν σ m (m + 1) adjoint ω.1 ≤ 2 * η →
      Blocks.upperBlockDerivativeSize P hP ν m h h0 ω.1 ≤ η →
      (3 : ℝ) ^ (-m) * normalizedL2On Q (fun x => w x - volumeAverage Q w.toFun) ≤ L * D →
      let g := blockLocalLoad σ (m + 1) adjoint B v.toFun
      IsDivFormWeakSolutionOn A V v g →
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * ((m + 1 : ℤ) : ℝ))) *
        blockFractionalSeminorm 0 (m + 1) g ≤ ENNReal.ofReal (L * η * D) →
      let G := ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (wstar.grad x)
      let J := ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A0 x) (wstar.grad x))
      let R := σ⁻¹ • J - (G + matToHilbertOperator d (comparisonOrient adjoint (B 0)) G)
      ‖R‖ ≤ C * (1 + L) * (η * D) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀, HC⟩ := block_good_radial_readouts d hd ζ hζ hcs hnn hrad hs hmass
  obtain ⟨C₁, hC₁, Hcomm⟩ := block_commutator_kernel d hζ hcs hs
  let K := (3 : ℝ) ^ (3 * (d : ℝ) / 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let C := C₀.toReal * (2 * K + 5) + C₁
  refine ⟨C, add_pos_of_nonneg_of_pos (by dsimp only [K]; positivity) hC₁, ?_⟩
  intro γ cstar P hP hγ ν m h h0 hh0 hh ω adjoint σ B A A0 Q V U w v wstar hw hv
    η L hη hη₁ hL D he hdef hsize hosc g hsol hload G J R
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  obtain ⟨hB, hBa, hder⟩ := block_upper_derivative_readout P hP ν m h h0 ω.1 adjoint hsize
  have henergy := block_parent_energy m (m + 1) (by omega) (by omega) ν.1 σ v wstar hv
  obtain ⟨hf, _⟩ :=
    HC P hP hγ ω ν m h h0 (m + 1) adjoint v hη.le hη₁ hK.le hL hD he hdef hB henergy hsol hload
  let k := fun x => radialMollifier ζ m (-x)
  let Ba := fun x => comparisonOrient adjoint (B x)
  let F₁ := fun x => HilbertVec.ofVec (matVecMul (A x - scalarMatrix σ) (v.grad x))
  let I₁ := ∫ x in V, k x • F₁ x
  let I₂ := ∫ x in V, k x • HilbertVec.ofVec (matVecMul (Ba x - Ba 0) (v.grad x))
  obtain ⟨hk, hkc, hks⟩ := block_mollifier_origin_support m hζ hcs hs
  have hsub : Q ⊆ V := by
    change openCube (0 : Vec d) _ ⊆ openCube 0 _
    rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hV : IsOpenBoundedConvexDomain V := by
    change IsOpenBoundedConvexDomain (openCube (0 : Vec d) _)
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hA : Continuous A := by
    have hc : Continuous (fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x) :=
      continuous_const.add (Blocks.retainedShellSum m ∅ ∅ ω.1).continuous
    cases adjoint
    · exact hc
    · exact hc.matrix_transpose
  have heq : A0 = fun x => A x + σ • Ba x :=
    funext (block_omitted_coeff_split hγ.1 P hP ν m h h0 hh0 hh ω adjoint)
  have hsplit : R = σ⁻¹ • I₁ + I₂ := by
    have h := block_flux_residual_split hV hk.continuous (hks.trans hsub) hA hBa.continuous
      v.grad_memVectorL2 hσ
    dsimp only at h
    change R = _
    dsimp only [R, J, G]
    rw [heq, ← hv]
    simpa only [matToHilbertOperator_apply, HilbertVec.applyMat_apply,
      HilbertVec.toVec_ofVec] using h
  have hI₁ : (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V.indicator F₁) 0 = I₁ := by
    rw [convolution_lsmul_swap]
    have he' : (fun x => radialMollifier ζ m (0 - x) • V.indicator F₁ x) =
        V.indicator (fun x => k x • F₁ x) := by
      funext x
      by_cases hx : x ∈ V <;> simp [hx, k]
    rw [he', integral_indicator hV.isOpen.measurableSet]
  have hI₁b : ‖σ⁻¹ • I₁‖ ≤ C₀.toReal * ((2 * K + 5 * L) * η * D) := by
    have hh := hf rfl
    change (ENNReal.ofReal σ)⁻¹ * ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      V.indicator F₁) 0‖ₑ ≤ _ at hh
    rw [hI₁] at hh
    have hj := ENNReal.toReal_mono (ENNReal.mul_ne_top hC₀.ne ENNReal.ofReal_ne_top) hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hσ.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * K + 5 * L) * η * D)] at hj
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
  have hI₂ : ‖I₂‖ ≤ C₁ * (η * (L * D)) := by
    let W := fun x => k x • HilbertVec.ofVec (matVecMul (Ba x - Ba 0) (w.grad x))
    have hz (x : Vec d) (hx : x ∉ Q) : W x = 0 := by
      have hkx : k x = 0 := by
        by_contra hf'
        exact hx (hks (subset_tsupport (f := k) hf'))
      simp only [W, hkx, zero_smul]
    have hI : I₂ = ∫ x in Q, W x := by
      change (∫ x in V, k x • HilbertVec.ofVec (matVecMul (Ba x - Ba 0) (v.grad x))) = _
      rw [hv, ← hw, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        hz x (fun hr' => hx (hsub hr'))), ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    rw [hI]
    exact (Hcomm m w hBa hη.le hder).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc hη.le) hC₁.le)
  rw [hsplit]
  refine (norm_add_le ..).trans ((add_le_add hI₁b hI₂).trans ?_)
  dsimp only [C]
  nlinarith only [mul_nonneg hC₁.le (mul_nonneg hη.le hD),
    mul_nonneg (mul_nonneg (ENNReal.toReal_nonneg (a := C₀)) (by positivity : 0 ≤ 2 * K * L + 5))
      (mul_nonneg hη.le hD)]

end SpontaneousStochasticity.Energy
