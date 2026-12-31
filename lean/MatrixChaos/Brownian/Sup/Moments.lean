module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import MatrixChaos.Brownian.Sup.Maximal
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.Moments.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Supremum moments of the Frobenius norm of the right Euler limit -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BigOperators

namespace MatrixChaos.Brownian

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem transpose_limit (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) (T : ℝ≥0)
    (π : ℕ → List ℝ≥0) (hπ : ∀ n, IsPartition T (π n))
    (hm : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInL2 P (fun n => eulerProd (fun s ω => (1 : ℝ) • (G s ω)ᵀ) (π n)) atTop
      (fun ω => (Y T ω)ᵀ) := by
  let h := (hG.transpose hd).isEulerDriver 1 T
  obtain ⟨L, _, hL⟩ := h.exists_limit
  let ρ (n : ℕ) := if T = 0 then [0] else uniformPartition T (2 ^ n)
  have hρ (n : ℕ) : IsPartition T (ρ n) := by
    by_cases hT : T = 0
    · simp only [ρ, hT]
      exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩
    · simp only [ρ, ite_eq_right hT]
      exact isPartition_uniformPartition (pos_iff_ne_zero.2 hT) (by positivity)
  have hρm : Tendsto (fun n => (mesh (ρ n) : ℝ)) atTop (𝓝 0) := by
    by_cases hT : T = 0
    · simpa only [ρ, hT, ite_true, mesh_singleton, NNReal.coe_zero] using tendsto_const_nhds
    · simpa only [ρ, ite_eq_right hT] using EulerL2.tendsto_mesh_uniformPartition
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)) T
  have he (n : ℕ) :
      eulerProd (fun s ω => (1 : ℝ) • (G s ω)ᵀ) (ρ n) =
        eulerProduct (fun s ω => (G s ω)ᵀ) 1 T (2 ^ n) := by
    rw [eulerProduct_eq_eulerProd]
    by_cases hT : T = 0
    · funext ω
      simp [ρ, hT]
    · simp only [ρ, ite_eq_right hT]
  have hF := tendstoInL2_eulerProduct_transpose_brownianSL hG T
  have heq : L =ᵐ[P] fun ω => (Y T ω)ᵀ :=
    ((hL atTop ρ (.of_forall hρ) hρm).ae_eq (by simpa only [he] using hF)).trans
      ((hY.2.2 T).symm.mono fun _ hx => congrArg transpose hx)
  have hMain := hL atTop π (.of_forall hπ) hm
  refine ⟨fun i j => (hMain.1 i j).ae_eq (heq.mono fun ω hx =>
    congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hx), fun i j => ?_⟩
  apply (hMain.2 i j).congr
  intro n
  exact eLpNorm_congr_ae (heq.mono fun ω hx => by simp only [hx])

private theorem entries_martingale (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) (i j : Fin d) :
    Martingale (fun s ω => Y s ω j i)
      (augmentedFiltration P (fun s ω => (1 : ℝ) • (G s ω)ᵀ)
        ((hG.transpose hd).isEulerDriver 1 0).measurable) P := by
  let ℱ := augmentedFiltration P (fun s ω => (1 : ℝ) • (G s ω)ᵀ)
    ((hG.transpose hd).isEulerDriver 1 0).measurable
  have hm (T : ℝ≥0) :
      Martingale (fun s ω => (Y (min s T) ω)ᵀ i j)
        ⟨fun s => ℱ (min s T), fun _ _ hst => ℱ.mono (min_le_min hst le_rfl),
          fun s => ℱ.le (min s T)⟩ P := by
    let h := (hG.transpose hd).isEulerDriver 1 T
    exact h.martingale_limit ℱ
      (fun u _ => h.measurable_augmentedFiltration u)
      (fun _ hs => h.indep_augmentedFiltration hs) (fun _ => le_sup_right)
      (fun _ _ hst => min_le_min hst le_rfl) (fun _ => min_le_right _ _)
      (fun s => continuous_id.matrix_transpose.measurable.comp (hY.1 (min s T)))
      (fun _ π hπ hm => transpose_limit hd hG hY _ π hπ hm) i j
  refine ⟨fun s => ?_, fun s t hst => ?_⟩
  · have hh := (hm s).stronglyMeasurable s
    change StronglyMeasurable[ℱ (min s s)] (fun ω => Y (min s s) ω j i) at hh
    have hss : min s s = s := min_self s
    revert hh
    rw [hss]
    exact id
  · simpa only [min_eq_left hst, min_self, transpose_apply] using (hm t).condExp_ae_eq hst

private noncomputable def toVec (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun ij => A ij.2 ij.1

private theorem toVec_continuous : Continuous (toVec (d := d)) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun ij =>
    (continuous_apply ij.1).comp (continuous_apply ij.2))

private theorem norm_toVec (A : Matrix (Fin d) (Fin d) ℝ) : ‖toVec A‖ = frobNorm A := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (frobNorm_nonneg A), frobNorm_sq_eq_sum_entries,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [toVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- Every Frobenius moment of order at least one of the compact-time supremum is finite. -/
theorem lintegral_iSup_frobNorm_rpow_brownianSL_lt_top (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (hY : IsContinuousVersion P Y (brownianSL hG))
    {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0) :
    ∫⁻ ω, ⨆ s ≤ t, ENNReal.ofReal (frobNorm (Y s ω) ^ p) ∂P < ⊤ := by
  let ℱ := augmentedFiltration P (fun s ω => (1 : ℝ) • (G s ω)ᵀ)
    ((hG.transpose hd).isEulerDriver 1 0).measurable
  let X (s : ℝ≥0) (ω : Ω) := toVec (Y s ω)
  let f (s : ℝ≥0) (ω : Ω) := ‖X s ω‖ ^ (2 * p)
  have he := entries_martingale hd hG hY
  have hX (s : ℝ≥0) : StronglyMeasurable[ℱ s] (X s) := by
    have hm : Measurable[ℱ s] (fun ω (ij : Fin d × Fin d) => Y s ω ij.2 ij.1) := by
      let : MeasurableSpace Ω := ℱ s
      exact Measurable.of_eval fun ij => (he ij.1 ij.2).stronglyMeasurable s |>.measurable
    exact ((PiLp.continuous_toLp _ _).measurable.comp hm).stronglyMeasurable
  have hf (s : ℝ≥0) : Integrable (f s) P := by
    have h := (integral_frobNorm_rpow_brownianSL_le hd hG (q := 2 * p) (by linarith) s).1
    have hh := h.congr ((hY.2.2 s).symm.mono
      fun _ hx => congrArg (fun A => frobNorm A ^ (2 * p)) hx)
    simpa only [f, X, norm_toVec] using hh
  have hXi (s : ℝ≥0) : Integrable (X s) P := by
    refine ((integrable_const (1 : ℝ)).add (hf s)).mono' ((hX s).mono (ℱ.le s)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    change ‖X s ω‖ ≤ 1 + ‖X s ω‖ ^ (2 * p)
    by_cases hb : 1 ≤ ‖X s ω‖
    · exact (Real.rpow_one _ ▸ Real.rpow_le_rpow_of_exponent_le hb
        (show 1 ≤ 2 * p by linarith)).trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_of_not_ge hb).trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hcond (s u : ℝ≥0) (hsu : s ≤ u) : P[X u | ℱ s] =ᵐ[P] X s := by
    have hij (ij : Fin d × Fin d) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ij).comp_condExp_comm (m := ℱ s) (hXi u)).trans
        ((he ij.1 ij.2).condExp_ae_eq hsu)
    filter_upwards [ae_all_iff.2 hij] with ω hω
    exact WithLp.ofLp_injective 2 (funext hω)
  have hsub : Submartingale f ℱ P := by
    refine ⟨fun s => ?_, fun s u hsu => ?_, hf⟩
    · exact ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * p)).comp
        continuous_norm).comp_stronglyMeasurable (hX s)
    · filter_upwards [hcond s u hsu,
        Integrable.norm_condExp_rpow_le (m := ℱ s) (f := X u) (by linarith : 1 ≤ 2 * p) (hf u)]
        with ω heq hle
      change ‖P[X u | ℱ s] ω‖ ^ (2 * p) ≤ P[f u | ℱ s] ω at hle
      rw [heq] at hle
      exact hle
  have hc : ∀ ω, Continuous fun s => f s ω := fun ω =>
    (toVec_continuous.comp (hY.2.1 ω)).norm.rpow_const (fun _ => Or.inr (by linarith))
  have hmax := lintegral_iSup_sqrt_submartingale_lt_top hsub
    (fun s ω => Real.rpow_nonneg (norm_nonneg _) _) hc t
  have hsqrt (s : ℝ≥0) (ω : Ω) : Real.sqrt (f s ω) = frobNorm (Y s ω) ^ p := by
    change Real.sqrt (‖toVec (Y s ω)‖ ^ (2 * p)) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), norm_toVec]
    congr 1
    ring
  simpa only [hsqrt] using hmax

end MatrixChaos.Brownian
