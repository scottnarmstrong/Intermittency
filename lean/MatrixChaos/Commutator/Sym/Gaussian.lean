module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance

/-! # Noncommutation of independent isotropic Gaussian matrices

For a fixed matrix, a single commutator entry is a linear Gaussian observable.
Its covariance with one diagonal entry gives nondegeneracy on almost every slice. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Commutator

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}
  {σ κ : ℝ}

private def entryMap (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem i j

private def commutatorEntry (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ where
  toFun B := (B * A - A * B) i j
  map_add' B C := by
    change ((B + C) * A - A * (B + C)) i j = (B * A - A * B) i j + (C * A - A * C) i j
    rw [add_mul, mul_add, add_sub_add_comm]
    rfl
  map_smul' c B := by
    change ((c • B) * A - A * (c • B)) i j = c * (B * A - A * B) i j
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rfl
  cont := by fun_prop

omit [IsProbabilityMeasure P] in
private theorem ae_ne_zero_of_gaussian {Y : Ω → ℝ} (hY : HasGaussianLaw Y P)
    (hv : Var[Y; P] ≠ 0) : ∀ᵐ ω ∂P, Y ω ≠ 0 := by
  rw [ae_iff]
  have hn : (Var[Y; P]).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg Y P) hv.symm)).ne'
  have hm : (P.map Y) ({0} : Set ℝ) = 0 := by
    rw [hY.map_eq_gaussianReal]
    exact gaussianReal_absolutelyContinuous _ hn (measure_singleton 0)
  rw [Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 0)] at hm
  simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using hm

private theorem entry_covariance (hc : HasCov P X (κ • isoTensor d σ 0)) (i j k l : Fin d) :
    cov[fun ω => X ω i j, fun ω => X ω k l; P] = κ * isoTensor d σ 0 i j k l := by
  rw [covariance_eq_sub (hc.1 i j).1 (hc.1 k l).1, (hc.1 i j).2, zero_mul, sub_zero]
  exact congrFun (congrFun (congrFun (congrFun hc.2 i) j) k) l

private theorem ae_offDiag_ne_zero (hG : HasGaussianLaw X P)
    (hc : HasCov P X (κ • isoTensor d σ 0)) (hκ : κ ≠ 0) (hLam : lambdaS d σ ≠ 0)
    {i j : Fin d} (hij : i ≠ j) : ∀ᵐ ω ∂P, X ω i j ≠ 0 := by
  have hY : HasGaussianLaw (fun ω => X ω i j) P :=
    hG.map_of_measurable (entryMap i j) (entryMap i j).continuous.measurable
  apply ae_ne_zero_of_gaussian hY
  rw [← covariance_self hY.aemeasurable, entry_covariance hc]
  simp [isoTensor, lambdaOmega, hij, Ne.symm hij, hκ, hLam]

private theorem commutatorEntry_covariance (hc : HasCov P X (κ • isoTensor d σ 0))
    {i j : Fin d} (hij : i ≠ j) (A : Matrix (Fin d) (Fin d) ℝ) :
    cov[fun ω => commutatorEntry A i j (X ω), fun ω => X ω i i; P] =
      κ * lambdaS d σ * A i j := by
  have h1 (k : Fin d) :
      MemLp (fun ω => A k j * X ω i k) 2 P := (hc.1 i k).1.const_mul _
  have h2 (k : Fin d) :
      MemLp (fun ω => A i k * X ω k j) 2 P := (hc.1 k j).1.const_mul _
  have he (ω : Ω) : commutatorEntry A i j (X ω) =
      (∑ k, A k j * X ω i k) - ∑ k, A i k * X ω k j := by
    change (X ω * A - A * X ω) i j = _
    simp only [Matrix.sub_apply, mul_apply]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (X ω i k) (A k j)]
  simp_rw [he]
  rw [covariance_fun_sub_left (memLp_finsetSum _ fun k _ => h1 k)
    (memLp_finsetSum _ fun k _ => h2 k) (hc.1 i i).1,
    covariance_fun_sum_left h1 (hc.1 i i).1,
    covariance_fun_sum_left h2 (hc.1 i i).1]
  simp_rw [covariance_const_mul_left, entry_covariance hc]
  have hi (k : Fin d) : A k j * (κ * isoTensor d σ 0 i k i i) =
      if k = i then A i j * (κ * (lambdaS d σ - lambdaS d σ / d)) else 0 := by
    by_cases h : k = i
    · subst k
      simp only [isoTensor, ite_true, mul_one]
      ring
    · simp [isoTensor, h, Ne.symm h]
  have hj (k : Fin d) : A i k * (κ * isoTensor d σ 0 k j i i) =
      if k = j then A i j * (κ * (- (lambdaS d σ / d))) else 0 := by
    by_cases h : k = j
    · subst k
      simp [isoTensor, Ne.symm hij]
    · simp [isoTensor, Ne.symm hij, h]
  simp only [hi, hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem ae_commutatorEntry_ne_zero (hG : HasGaussianLaw X P)
    (hc : HasCov P X (κ • isoTensor d σ 0)) (hκ : κ ≠ 0) (hLam : lambdaS d σ ≠ 0)
    {i j : Fin d} (hij : i ≠ j) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A i j ≠ 0) :
    ∀ᵐ ω ∂P, (X ω * A - A * X ω) i j ≠ 0 := by
  let L := commutatorEntry A i j
  have hY : HasGaussianLaw (fun ω => L (X ω)) P :=
    hG.map_of_measurable L L.continuous.measurable
  apply ae_ne_zero_of_gaussian hY
  intro hv
  have he : (fun ω => L (X ω)) =ᵐ[P] (fun _ => ∫ ω, L (X ω) ∂P) :=
    ae_eq_integral_of_variance_eq_zero hY.memLp_two hv
  have hcov := commutatorEntry_covariance hc hij A
  change cov[fun ω => L (X ω), fun ω => X ω i i; P] = _ at hcov
  rw [covariance_eq_sub hY.memLp_two (hc.1 i i).1, (hc.1 i i).2, mul_zero, sub_zero] at hcov
  have hz : (∫ ω, L (X ω) * X ω i i ∂P) = 0 := by
    calc
      _ = ∫ ω, (∫ x, L (X x) ∂P) * X ω i i ∂P := by
        apply integral_congr_ae
        filter_upwards [he] with ω hω
        rw [hω]
      _ = 0 := by rw [integral_const_mul, (hc.1 i i).2, mul_zero]
  exact (mul_ne_zero (mul_ne_zero hκ hLam) hA) (hcov.symm.trans hz)

private theorem measurableSet_commutatorEntry_ne_zero (i j : Fin d) :
    MeasurableSet {z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      (z.2 * z.1 - z.1 * z.2) i j ≠ 0} := by
  let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.measurableSet

/-- Two independent centred Gaussian matrices with positive symmetric isotropic covariance
almost surely do not commute. The off-diagonal entry used in the proof is fixed in advance. -/
theorem ae_not_commute_of_hasCov_isoTensor (hd : 2 ≤ d) (hσ : 0 < σ) (hκ : 0 < κ)
    (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ • isoTensor d σ 0)) (hc₁ : HasCov P X₁ (κ • isoTensor d σ 0))
    (hind : IndepFun X₀ X₁ P) : ∀ᵐ ω ∂P, ¬ Commute (X₁ ω) (X₀ ω) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    change (0 : ℕ) = 1 at this
    omega
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hLam : lambdaS d σ ≠ 0 := by
    unfold lambdaS
    positivity
  have hm := measurableSet_commutatorEntry_ne_zero (d := d) i j
  have hpair := hG₀.aemeasurable.prodMk hG₁.aemeasurable
  have hentry : ∀ᵐ ω ∂P, (X₁ ω * X₀ ω - X₀ ω * X₁ ω) i j ≠ 0 := by
    apply (ae_map_iff hpair hm).mp
    rw [hind.map_prod_eq_prod_map_map hG₀.aemeasurable hG₁.aemeasurable]
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    have hslice : ∀ᵐ A ∂P.map X₀, A i j ≠ 0 :=
      (ae_map_iff hG₀.aemeasurable ((isClosed_eq (continuous_id.matrix_elem i j)
        continuous_const).isOpen_compl.measurableSet)).mpr
        (ae_offDiag_ne_zero hG₀ hc₀ hκ.ne' hLam hij)
    filter_upwards [hslice] with A hA
    exact (ae_map_iff hG₁.aemeasurable (hm.preimage measurable_prodMk_left)).mpr
      (ae_commutatorEntry_ne_zero hG₁ hc₁ hκ.ne' hLam hij hA)
  filter_upwards [hentry] with ω hω hcomm
  exact hω (by rw [hcomm.eq, sub_self, Matrix.zero_apply])

end MatrixChaos.Commutator
