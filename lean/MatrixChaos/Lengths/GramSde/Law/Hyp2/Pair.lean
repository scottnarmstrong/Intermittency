module

public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Lengths.Law.LeftSymmetry
public import MatrixChaos.Brownian.Api.Symmetries
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Brownian.Law.Euler
import MatrixChaos.Common.Euler.Defs.Partition
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.leftBrownian_spec

/-! # Joint orthogonal invariance of the law of `(𝐇_t, G_t - G_0)`

`sections/06-pf-brownian.tex:47`. For `R ∈ O(d)` the pair `(𝐇_t, β(G_t - G_0))` has the same law as
`(R 𝐇_t Rᵗ, R β(G_t - G_0) Rᵗ)`. The Euler limit of the rotated driver is the rotation of the Euler
limit (`eulerProd_conj`), and the pair of Euler limits `(𝐇_t, 1 + β(G_t - G_0))` has a law depending
only on the increment laws (`identDistrib_eulerLimit_of_fdd`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The Euler limit of the rotated driver is the rotation of the Euler limit. -/
theorem leftBrownian_conj_ae (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
    (fun ω => R * leftBrownian hG β t ω * Rᵀ) =ᵐ[P] leftBrownian (hG.conj hd hR) β t := by
  have he (n : ℕ) (ω : Ω) :
      R * eulerProduct G β t (2 ^ n) ω * Rᵀ =
        eulerProduct (fun u ω => R * G u ω * Rᵀ) β t (2 ^ n) ω := by
    simp only [eulerProduct_eq_eulerProd]
    rw [Lengths.eulerProd_conj _ hR]
    simp only [mul_smul_comm, smul_mul_assoc]
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_prodMk (leftBrownian_spec hG β t).1.tendstoInMeasure
    (leftBrownian_spec (hG.conj hd hR) β t).1.tendstoInMeasure).exists_seq_tendsto_ae
  filter_upwards [hφ] with ω hω
  have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => R * A * Rᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact tendsto_nhds_unique ((((hc.tendsto _).comp ((continuous_fst.tendsto _).comp hω))).congr
    fun n => he (φ n) ω) ((continuous_snd.tendsto _).comp hω)

/-- The pair of Euler limits `(𝐇_t, 1 + β(G_t - G_0))` over the partitions `uniformPartition` and
`[0, t]`. -/
private theorem tendstoInL2_pair (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) (k : Fin 2) :
    TendstoInL2 P (fun n => eulerProd (fun u ω => β • G u ω)
        (if k = 0 then uniformPartition t (2 ^ n) else [0, t])) atTop
      (![⇑(leftBrownian hG β t), fun ω => 1 + (β • G t ω - β • G 0 ω)] k) := by
  fin_cases k
  · simp only [Fin.zero_eta, ite_true, Matrix.cons_val_zero, ← eulerProduct_eq_eulerProd]
    exact (leftBrownian_spec hG β t).1
  · have hm (i j : Fin d) : MemLp (fun ω => (1 + (β • G t ω - β • G 0 ω)) i j) 2 P := by
      have h1 : MemLp (fun ω => β * G t ω i j) 2 P := ((hG.cov t).1 i j).1.const_mul β
      have h0 : MemLp (fun ω => β * G 0 ω i j) 2 P := ((hG.cov 0).1 i j).1.const_mul β
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hc : MemLp (fun _ : Ω => (1 : Matrix (Fin d) (Fin d) ℝ) i j) 2 P := memLp_const _
      exact MemLp.add hc (MemLp.sub h1 h0)
    refine ⟨hm, fun i j => ?_⟩
    simp [eulerProd]

/-- **Joint conjugation invariance.**  The law of `(𝐇_t, β(G_t - G_0))` is invariant under
`(A, B) ↦ (R A Rᵗ, R B Rᵗ)` for `R ∈ O(d)`. -/
theorem identDistrib_conj_leftBrownian_pair (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (t : ℝ≥0) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω => (R * leftBrownian hG β t ω * Rᵀ, R * (β • (G t ω - G 0 ω)) * Rᵀ))
      (fun ω => (leftBrownian hG β t ω, β • (G t ω - G 0 ω))) P P := by
  have hRG := hG.conj hd hR
  have hl := Brownian.identDistrib_eulerLimit_of_fdd (B := fun u ω => β • (R * G u ω * Rᵀ))
    (B' := fun u ω => β • G u ω) (P := P) (P' := P)
    (fun k n => if k = 0 then uniformPartition t (2 ^ n) else [0, t])
    (L := ![⇑(leftBrownian hRG β t), fun ω => 1 + (β • (R * G t ω * Rᵀ) - β • (R * G 0 ω * Rᵀ))])
    (L' := ![⇑(leftBrownian hG β t), fun ω => 1 + (β • G t ω - β • G 0 ω)])
    (fun {n} s u => by
      simpa only [← smul_sub] using Brownian.identDistrib_brownianIncrements hRG hG β s u)
    (tendstoInL2_pair hRG β t) (tendstoInL2_pair hG β t)
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hΦ : Measurable fun z : Fin 2 → Matrix (Fin d) (Fin d) ℝ => (z 0, z 1 - 1) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).sub_const 1)
  have h2 := hl.comp hΦ
  simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, ← smul_sub] at h2
  have hae : (fun ω => (R * leftBrownian hG β t ω * Rᵀ, R * (β • (G t ω - G 0 ω)) * Rᵀ)) =ᵐ[P]
      fun ω => (leftBrownian hRG β t ω, β • (R * G t ω * Rᵀ - R * G 0 ω * Rᵀ)) := by
    filter_upwards [leftBrownian_conj_ae hd hG β t hR] with ω hω
    rw [hω]
    simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact (IdentDistrib.of_ae_eq h2.aemeasurable_fst hae.symm).symm.trans h2

end MatrixChaos
