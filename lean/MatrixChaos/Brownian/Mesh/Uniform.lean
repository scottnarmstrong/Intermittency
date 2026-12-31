module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform meshes for Brownian Euler products

The dyadic limit in D1 is also the limit over all uniform meshes (06:14–19).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Brownian.Mesh

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem tendstoInL2_uniform {β : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hG : IsSlBrownian P G σS2 σΩ2) {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L) :
    TendstoInL2 P (eulerProduct G β T) atTop L := by
  let := (hG.isEulerDriver β T).isProbabilityMeasure
  obtain ⟨M, _, hM⟩ := (hG.isEulerDriver β T).exists_limit
  have hp : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hdy : TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop M := by
    simpa only [eulerProduct_eq_eulerProd] using
      hM atTop (fun n : ℕ => uniformPartition T (2 ^ n))
        (.of_forall fun _ => isPartition_uniformPartition hT (by positivity))
        (EulerL2.tendsto_mesh_uniformPartition hp T)
  have hfull : TendstoInL2 P (fun n => eulerProduct G β T n) atTop M := by
    simpa only [eulerProduct_eq_eulerProd] using
      hM atTop (uniformPartition T)
        ((eventually_gt_atTop (0 : ℕ)).mono fun _ hn => isPartition_uniformPartition hT hn)
        (EulerL2.tendsto_mesh_uniformPartition tendsto_id T)
  have hae := hdy.ae_eq hL
  refine ⟨hL.1, fun i j => (hfull.2 i j).congr fun n => eLpNorm_congr_ae ?_⟩
  exact hae.mono fun ω hω => congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => eulerProduct G β T n ω i j - A i j) hω

end MatrixChaos.Brownian.Mesh
