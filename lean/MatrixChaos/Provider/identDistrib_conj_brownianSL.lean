module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.brownianSL_spec

/-! Proof of `MatrixChaos.identDistrib_conj_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), first sentence: for every `R ∈ O(d)` the process `(R 𝐅_t Rᵗ)_t` has the
law of `(𝐅_t)_t` (finite-dimensional distributions). -/
theorem identDistrib_conj_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {n : ℕ}
    (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => R * brownianSL hG (t i) ω * Rᵀ) (fun ω i => brownianSL hG (t i) ω)
      P P := by
  let hRG := hG.conj hd hR
  let C : Matrix (Fin d) (Fin d) ℝ →* Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun A => R * A * Rᵀ
      map_one' := by rw [Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hR]
      map_mul' := fun A B => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᵀ R (B * Rᵀ),
          (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR, Matrix.one_mul] }
  have hC : Continuous C := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have he (s : ℝ≥0) (m : ℕ) (ω : Ω) :
      C (eulerProductRight G s m ω) =
        eulerProductRight (fun u ω => R * G u ω * Rᵀ) s m ω := by
    rw [eulerProductRight, map_list_prod]
    simp only [eulerProductRight, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro j _
    change R * (1 + meshIncrement G s m j ω) * Rᵀ = _
    simp only [meshIncrement, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hR]
  have hae (i : Fin n) : (fun ω => R * brownianSL hG (t i) ω * Rᵀ) =ᵐ[P]
      brownianSL hRG (t i) := by
    have h₁ := (brownianSL_spec hG (t i)).1.tendstoInMeasure
    have h₂ := (brownianSL_spec hRG (t i)).1.tendstoInMeasure
    obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_prodMk h₁ h₂).exists_seq_tendsto_ae
    filter_upwards [hφ] with ω hω
    have ha := (hC.tendsto _).comp ((continuous_fst.tendsto _).comp hω)
    have hb := (continuous_snd.tendsto _).comp hω
    exact tendsto_nhds_unique (ha.congr fun m => he (t i) (2 ^ φ m) ω) hb
  have hl := hRG.identDistrib_brownianSL_fdd hG t
  exact (IdentDistrib.of_ae_eq hl.aemeasurable_fst
    ((ae_all_iff.2 hae).mono fun _ h => funext fun i => (h i).symm)).symm.trans hl

end MatrixChaos.Provider
