module

public import MatrixChaos.Frozen.Defs.leftBrownian
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Drivers
public import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.leftBrownian_spec

/-! # Orthogonal conjugation of the left Brownian Euler limit -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos.Lengths

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

omit [MeasurableSpace Ω] in
/-- Orthogonal conjugation commutes with the Euler product of a driver. -/
theorem eulerProd_conj
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ)
    (π : List ℝ≥0) (ω : Ω) :
    R * eulerProd B π ω * Rᵀ = eulerProd (fun u ω => R * B u ω * Rᵀ) π ω := by
  have hRt := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR
  have hRR := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hR
  let C : Matrix (Fin d) (Fin d) ℝ →* Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun A => R * A * Rᵀ
      map_one' := by rw [Matrix.mul_one, hRR]
      map_mul' := fun A D => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᵀ R (D * Rᵀ), hRt, Matrix.one_mul] }
  change C (eulerProd B π ω) = _
  rw [eulerProd, map_list_prod]
  simp only [eulerProd, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro z _
  change R * (1 + (B z.2 ω - B z.1 ω)) * Rᵀ = _
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_one, hRR]

/-- At fixed time the law of the left Brownian Euler limit is invariant under orthogonal
conjugation, for any of the isotropic covariance parameters. -/
theorem identDistrib_conj_leftBrownian [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω => R * leftBrownian hG β t ω * Rᵀ) (leftBrownian hG β t) P P := by
  let hRG := hG.conj hd hR
  have hl : IdentDistrib (leftBrownian hRG β t) (leftBrownian hG β t) P P :=
    (hRG.identDistrib_leftBrownian_fdd hG β (fun _ : Fin 1 => t)).comp (measurable_pi_apply 0)
  have he (n : ℕ) (ω : Ω) :
      R * eulerProduct G β t (2 ^ n) ω * Rᵀ =
        eulerProduct (fun u ω => R * G u ω * Rᵀ) β t (2 ^ n) ω := by
    simp only [eulerProduct_eq_eulerProd, eulerProd_conj _ hR, mul_smul_comm, smul_mul_assoc]
  have h₁ := (leftBrownian_spec hG β t).1.tendstoInMeasure
  have h₂ := (leftBrownian_spec hRG β t).1.tendstoInMeasure
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_prodMk h₁ h₂).exists_seq_tendsto_ae
  have hae : (fun ω => R * leftBrownian hG β t ω * Rᵀ) =ᵐ[P] leftBrownian hRG β t := by
    filter_upwards [hφ] with ω hω
    have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => R * A * Rᵀ) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have ha := (hc.tendsto _).comp ((continuous_fst.tendsto _).comp hω)
    have hb := (continuous_snd.tendsto _).comp hω
    exact tendsto_nhds_unique (ha.congr fun n => he (φ n) ω) hb
  exact (IdentDistrib.of_ae_eq hl.aemeasurable_fst hae.symm).symm.trans hl

end MatrixChaos.Lengths
