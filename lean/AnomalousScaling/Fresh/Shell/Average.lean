module

public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Model.Core.Model
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import AnomalousScaling.Fresh.Shell.Concentration
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-!
# Pairings and averages of a one-shell matrix

AZ Lemma 6.1(a), `06-fresh.tex:39–40` and `56–60`. By duality, a pairing of `Ψ_U ξ` with a
deterministic `L²` field is a pairing of the shell with a deterministic matrix field, which
(e.fr.conc) bounds. Averages over measurable subsets are such pairings.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

variable {d : ℕ}

/-- A `ψ₂` bound for the entries gives one for the operator norm of a random matrix. -/
theorem psi2Norm_matrixOperatorNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Mat d} (hA : ∀ i l, Measurable fun ω ↦ A ω i l) {B : ℝ}
    (h : ∀ i l, psi2Norm (fun ω ↦ A ω i l) μ ≤ ENNReal.ofReal B) :
    psi2Norm (fun ω ↦ matrixOperatorNorm (A ω)) μ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * B) := by
  let X (p : Fin d × Fin d) (ω : Ω) : ℝ := |A ω p.1 p.2|
  have hm (p : Fin d × Fin d) : AEStronglyMeasurable (X p) μ :=
    (hA p.1 p.2).norm.aestronglyMeasurable
  have h1 : psi2Norm (fun ω ↦ matrixOperatorNorm (A ω)) μ ≤
      psi2Norm (fun ω ↦ ∑ p, X p ω) μ := by
    refine psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry (A ω)
  have h2 (p : Fin d × Fin d) : psi2Norm (X p) μ ≤ ENNReal.ofReal B :=
    (psi2Norm_norm (μ := μ) (fun ω ↦ A ω p.1 p.2)).le.trans (h p.1 p.2)
  refine h1.trans ((psi2Norm_sum_le (μ := μ) (X := X) Finset.univ fun p _ ↦ hm p).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal B) fun p _ ↦ h2 p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast, sq]

variable [NeZero d] {U : Set (Vec d)}

/-- Duality: a pairing of `Ψ_U ξ` with `g` is a pairing of the shell with the deterministic
field `1_U ∇u ⊗ ξ`, `u = F(U, 0, g; I)`, and `‖∇u‖ ≤ ‖g‖`. -/
theorem exists_oneShell_dualField (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (g : HilbertVectorL2 U) (ξ : Vec d) :
    ∃ χ : Fin d → Fin d → Vec d → ℝ, (∀ i l, MemLp (χ i l) 2 volume) ∧
      (∀ i l, ∀ x ∉ U, χ i l x = 0) ∧
      (∑ i, ∑ l, ∫ x, χ i l x ^ 2) ≤ (vecNorm ξ * ‖g‖) ^ 2 ∧
      ∀ j : ShellField d, ⟪g, oneShellGrad hU j ξ⟫ = shellPairing χ j := by
  let w := solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
    (hilbertVectorL2ToVectorL2 g)
  let Du := ZeroTraceSobolev.gradient w
  let v := hilbertVectorL2ToVectorL2 Du
  have hv (i : Fin d) : MemLp (fun x ↦ v x i) 2 (volume.restrict U) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp' (Lp.memLp v)
  let χ (i l : Fin d) := U.indicator fun x ↦ v x i * ξ l
  have hχ (i l : Fin d) : MemLp (χ i l) 2 volume :=
    (memLp_indicator_iff_restrict hU.1.measurableSet).2 ((hv i).mul_const (ξ l))
  have hχ0 (i l : Fin d) (x : Vec d) (hx : x ∉ U) : χ i l x = 0 := Set.indicator_of_notMem hx _
  have hnorm : ‖Du‖ ≤ ‖g‖ := by
    obtain ⟨T, hT, h⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
      (isUniformlyElliptic_one U)
    rw [show Du = T g from (h g).symm]
    exact (T.le_opNorm g).trans
      ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _))
  have hsum : ∑ i, ∫ x in U, v x i ^ 2 = ‖Du‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ (hv i).integrable_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 Du] with x hx
    rw [HilbertVec.inner_def, ← hx]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  refine ⟨χ, hχ, hχ0, ?_, fun j ↦ ?_⟩
  · have h (i l : Fin d) : ∫ x, χ i l x ^ 2 = (∫ x in U, v x i ^ 2) * ξ l ^ 2 := by
      rw [← integral_mul_const, ← integral_indicator hU.1.measurableSet]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ U
      · simp only [χ, Set.indicator_of_mem hx, mul_pow]
      · simp only [χ, Set.indicator_of_notMem hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
    have hξ : ∑ l, ξ l ^ 2 = vecNorm ξ ^ 2 := by
      rw [vecNorm_sq_eq_vecNormSq]
      exact Finset.sum_congr rfl fun l _ ↦ sq _
    simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, hξ, mul_pow, mul_comm (vecNorm ξ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
  · have h1 := AnomalousScaling.Prelim.Shell.solutionZeroTrace_id_inner hU (isUniformlyElliptic_one U) g
      (solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
        (hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j ξ)))
    have h2 := AnomalousScaling.Prelim.Shell.solutionZeroTrace_id_inner hU (isUniformlyElliptic_one U)
      (oneShellForcing hU.2.1 j ξ) w
    have h3 : ⟪g, oneShellGrad hU j ξ⟫ = ⟪oneShellForcing hU.2.1 j ξ, Du⟫ := by
      rw [real_inner_comm] at h2
      exact neg_injective (h1.symm.trans ((real_inner_comm _ _).trans
        ((real_inner_comm _ _).symm.trans h2)))
    have h6 : shellPairing χ j = ∫ x in U, ∑ i, ∑ l, χ i l x * j x i l :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hχ0 _ _ x hx]).symm
    rw [h3, h6, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_oneShellForcing hU.2.1 j ξ, coeFn_hilbertVectorL2ToVectorL2 Du,
      ae_restrict_mem hU.1.measurableSet] with x h4 h5 hx
    rw [h4, HilbertVec.inner_def, HilbertVec.toVec_ofVec, ← h5]
    change ∑ i, (∑ l, j x i l * ξ l) * v x i = ∑ i, ∑ l, χ i l x * j x i l
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [χ, Set.indicator_of_mem hx]
    ring

/-- A pairing of `Ψ_U ξ` with a deterministic field is measurable in the shell. -/
theorem measurable_oneShellGrad_inner (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (g : HilbertVectorL2 U) (ξ : Vec d) :
    Measurable fun j : ShellField d ↦ ⟪g, oneShellGrad hU j ξ⟫ := by
  obtain ⟨χ, hχ, _, _, h⟩ := exists_oneShell_dualField hU g ξ
  simp only [h]
  exact measurable_shellPairing hχ

/-- The `ψ₂` bound for pairings of the one-shell matrix with deterministic fields. -/
theorem exists_psi2Norm_oneShellGrad_inner_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (g : HilbertVectorL2 U) (ξ : Vec d),
      psi2Norm (fun ω : ℤ → ShellField d ↦ ⟪g, oneShellGrad hU (ω k) ξ⟫) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) *
          (vecNorm ξ * ‖g‖)) := by
  obtain ⟨C, hC, hconc⟩ := exists_psi2Norm_shellPairing_le d
  refine ⟨C, hC, fun M γ cstar hM k U hU g ξ ↦ ?_⟩
  obtain ⟨χ, hχ, hχ0, hsq, h⟩ := exists_oneShell_dualField hU g ξ
  simp only [h]
  refine (hconc M γ cstar hM k χ hχ U hU.2.1 hχ0).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (vecNorm_nonneg _) (norm_nonneg _)))

/-- An average of `Ψ_U` over `D ⊆ U` as a pairing with a deterministic field. -/
private theorem exists_oneShell_averageField (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {D : Set (Vec d)} (hD : MeasurableSet D) (hDU : D ⊆ U) (hD0 : 0 < volume D) (i : Fin d) :
    ∃ g : HilbertVectorL2 U, ‖g‖ = (√(volume D).toReal)⁻¹ ∧
      ∀ (j : ShellField d) (l : Fin d),
        volumeAverageMat D (oneShellMatrix hU j) i l = ⟪g, oneShellGrad hU j (basisVec l)⟫ := by
  have hfin : volume D < ⊤ := (measure_mono hDU).trans_lt hU.2.1.measure_lt_top
  have hp : 0 < (volume D).toReal := ENNReal.toReal_pos hD0.ne' hfin.ne
  have hres : (volume.restrict U) D = volume D := by
    rw [Measure.restrict_apply hD, Set.inter_eq_left.2 hDU]
  let c : HilbertVec d := HilbertVec.ofVec ((volume D).toReal⁻¹ • basisVec i)
  let g : HilbertVectorL2 U := indicatorConstLp 2 hD (μ := volume.restrict U)
    (hres.symm ▸ hfin.ne) c
  have hc : ‖c‖ = (volume D).toReal⁻¹ := by
    have h1 : ‖HilbertVec.ofVec (basisVec i : Vec d)‖ = 1 := by
      rw [← euclideanNorm_eq_norm_ofVec]
      refine (sq_eq_sq₀ (euclideanNorm_nonneg _) zero_le_one).1 ?_
      rw [euclideanNorm_sq, one_pow]
      simp [vecNormSq, vecDot, basisVec_apply]
    change ‖HilbertVec.ofVecL d ((volume D).toReal⁻¹ • basisVec i)‖ = _
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le)]
    exact (congrArg _ h1).trans (mul_one _)
  refine ⟨g, ?_, fun j l ↦ ?_⟩
  · rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, hc, measureReal_def, hres,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
    have hs : √(volume D).toReal ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    refine (eq_inv_of_mul_eq_one_left ?_)
    rw [mul_assoc, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ, Measure.restrict_restrict hD,
      Set.inter_eq_left.2 hDU]
    change (volume D).toReal⁻¹ * ∫ x in D, oneShellMatrix hU j x i l = _
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDU
      (oneShellMatrix_mulVec_ae hU j (basisVec l))] with x hx
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec, ← hx]
    have he : matVecMul (oneShellMatrix hU j x) (basisVec l) i = oneShellMatrix hU j x i l := by
      simp [matVecMul, basisVec_apply]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, basisVec_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [he]

/-- The averages of `Ψ_U` are measurable in the shell. -/
theorem measurable_average_oneShellMatrix (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {D : Set (Vec d)} (hD : MeasurableSet D) (hDU : D ⊆ U) (hD0 : 0 < volume D) (i l : Fin d) :
    Measurable fun j : ShellField d ↦ volumeAverageMat D (oneShellMatrix hU j) i l := by
  obtain ⟨g, _, h⟩ := exists_oneShell_averageField hU hD hDU hD0 i
  simp only [h]
  exact measurable_oneShellGrad_inner hU g _

/-- AZ Lemma 6.1(a). -/
theorem exists_psi2Norm_average_oneShellMatrix_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (D : Set (Vec d)), MeasurableSet D → D ⊆ U → 0 < volume D →
      psi2Norm (fun ω : ℤ → ShellField d ↦
          matrixOperatorNorm (volumeAverageMat D (oneShellMatrix hU (ω k)))) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) *
          √((3 : ℝ) ^ (k * (d : ℤ)) / (volume D).toReal)) := by
  obtain ⟨C, hC, hpair⟩ := exists_psi2Norm_oneShellGrad_inner_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, fun M γ cstar hM k U hU D hD hDU hD0 ↦ ?_⟩
  have hb : √((3 : ℝ) ^ (k * (d : ℤ)) / (volume D).toReal) =
      (3 : ℝ) ^ ((k : ℝ) * d / 2) * (√(volume D).toReal)⁻¹ := by
    have h : (3 : ℝ) ^ (k * (d : ℤ)) = (3 : ℝ) ^ ((k : ℝ) * d) := by
      rw [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Real.sqrt_div (zpow_nonneg (by norm_num) _), div_eq_mul_inv, h,
      Real.sqrt_eq_rpow ((3 : ℝ) ^ ((k : ℝ) * d)), ← Real.rpow_mul (by norm_num), mul_one_div]
  have hentry (i l : Fin d) : psi2Norm (fun ω : ℤ → ShellField d ↦
      volumeAverageMat D (oneShellMatrix hU (ω k)) i l) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) *
          √((3 : ℝ) ^ (k * (d : ℤ)) / (volume D).toReal)) := by
    obtain ⟨g, hg, h⟩ := exists_oneShell_averageField hU hD hDU hD0 i
    have hl : vecNorm (basisVec l : Vec d) = 1 := by
      refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1 ?_
      rw [vecNorm_sq_eq_vecNormSq, one_pow]
      simp [vecNormSq, vecDot, basisVec_apply]
    simp only [h]
    refine (hpair M γ cstar hM k U hU g (basisVec l)).trans_eq ?_
    rw [hl, one_mul, hg, hb]
    ring_nf
  refine (psi2Norm_matrixOperatorNorm_le (fun i l ↦
    (measurable_average_oneShellMatrix hU hD hDU hD0 i l).comp
      (ShellField.measurable_shellCoordinate k)) hentry).trans_eq ?_
  ring_nf

end AnomalousScaling.Fresh
