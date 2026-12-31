module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.expProduct
public import MatrixChaos.Frozen.Defs.meshMean
import MatrixChaos.Brownian.Mesh.Normalization
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Perturbed

/-! # The uniform-mesh exponential products

Substitute the centered Gaussian corrections into the general Euler perturbation theorem.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace Filter Topology
open scoped NNReal

namespace MatrixChaos.Brownian.Mesh

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

private theorem mesh_prod_map_smul (m : ℝ) (l : List (Matrix (Fin d) (Fin d) ℝ)) :
    (l.map (m • ·)).prod = (m ^ l.length) • l.prod := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, List.length_cons, pow_succ',
      List.prod_cons]

omit [MeasurableSpace Ω] in
private theorem perturbedEulerProd_meshExp (m β : ℝ) (T : ℝ≥0) (N : ℕ) (ω : Ω) :
    EulerL2.perturbedEulerProd (fun t ω => β • G t ω)
      (fun _ _ => meshExpCorrection m) (uniformPartition T N) ω =
      m ^ (-(N : ℤ)) • expProduct G β T N ω := by
  have he (A : Matrix (Fin d) (Fin d) ℝ) :
      1 + A + meshExpCorrection m A = m⁻¹ • exp A := by
    simp only [meshExpCorrection]
    abel
  let f := fun j => exp (β • meshIncrement G T N j ω)
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  simpa only [EulerL2.perturbedEulerProd, zip_tail_uniformPartition, ← List.map_reverse,
    List.map_map, Function.comp_def, ← smul_sub, meshIncrement, he, expProduct, f,
    List.length_map, List.length_reverse, List.length_range] using
    mesh_prod_map_smul m⁻¹ ((List.range N).reverse.map f)

/-- The normalized exponential products have the uniform Euler limit. -/
theorem tendstoInL2_normalizedExp (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {T : ℝ≥0} (hT : 0 < T) {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun N => eulerProduct G β T N) atTop L) :
    (∀ᶠ N in atTop, meshMean P G β T N ≠ 0) ∧
      TendstoInL2 P (fun N ω => meshMean P G β T N ^ (-(N : ℤ)) • expProduct G β T N ω) atTop L := by
  let hB := hG.isEulerDriver β T
  let := hB.isProbabilityMeasure
  obtain ⟨C, hC⟩ := exists_meshExpCorrection hd hG β T
  refine ⟨hC.mono fun _ h => h.1, ?_⟩
  let K := fun (n : ℕ) (_ _ : ℝ≥0) => meshExpCorrection (d := d) (meshMean P G β T n)
  have he : TendstoInL2 P (fun N => eulerProd (fun t ω => β • G t ω) (uniformPartition T N))
      atTop L := by simpa only [eulerProduct_eq_eulerProd] using hL
  have h := hB.tendstoInL2_perturbed (π := uniformPartition T) C K
    (fun n _ _ => (continuous_meshExpCorrection (meshMean P G β T n)).measurable)
    ((eventually_gt_atTop (0 : ℕ)).mono fun _ hn => isPartition_uniformPartition hT hn)
    (EulerL2.tendsto_mesh_uniformPartition tendsto_id T) he ?_
  · have eqProd : (fun n => EulerL2.perturbedEulerProd (fun t ω => β • G t ω)
          (K n) (uniformPartition T n)) =
        fun N ω => meshMean P G β T N ^ (-(N : ℤ)) • expProduct G β T N ω := by
      funext n ω
      exact perturbedEulerProd_meshExp _ β T n ω
    rw [← eqProd]
    exact h
  · filter_upwards [hC] with N hN p hp
    rw [zip_tail_uniformPartition] at hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    have hab : (j : ℝ≥0) * T / N ≤ ((j : ℝ≥0) + 1) * T / N := by
      rw [add_one_mul, add_div]
      exact le_self_add
    have hδ : ((j : ℝ≥0) + 1) * T / N - j * T / N = T / N := by
      rw [add_one_mul, add_div, add_tsub_cancel_left]
    simpa only [K, smul_sub] using hN.2 hab hδ

end MatrixChaos.Brownian.Mesh
