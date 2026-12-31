module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Law.Distribution
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Frozen.leftBrownian_spec
import Mathlib.Data.Fin.Rev
import Mathlib.Probability.IdentDistribIndep

/-! # Transposition of `𝐅`

Transposing `𝐅_t` gives the left Brownian motion driven by the transposed noise (reverse the finite
products and pass to the limit). Reversing the order of the independent increments shows that
`𝐅_tᵗ` has the law of `𝐅_t`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- `𝐅_tᵗ` is the left Brownian motion with coupling `1` driven by the transposed noise. -/
theorem IsSlBrownian.transpose_brownianSL_ae_eq (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hGt : IsSlBrownian P (fun t ω => (G t ω)ᵀ) (1 / 2) (1 / 2)) (t : ℝ≥0) :
    (fun ω => (brownianSL hG t ω)ᵀ) =ᵐ[P] leftBrownian hGt 1 t := by
  have h := (brownianSL_spec hG t).1
  have ht : TendstoInL2 P (fun n ω => eulerProduct (fun s ω => (G s ω)ᵀ) 1 t (2 ^ n) ω)
      atTop (fun ω => (brownianSL hG t ω)ᵀ) := by
    refine ⟨fun i j => h.1 j i, fun i j => ?_⟩
    simpa only [← transpose_eulerProductRight, transpose_apply] using h.2 j i
  exact ht.ae_eq (leftBrownian_spec hGt 1 t).1

omit [IsProbabilityMeasure P] in
private theorem identDistrib_transpose_eulerProductRight
    (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (t : ℝ≥0) (N : ℕ) :
    IdentDistrib (fun ω => (eulerProductRight G t N ω)ᵀ) (eulerProductRight G t N) P P := by
  let hGt := hG.transpose hd
  let r (j : ℕ) : ℝ≥0 := (j : ℝ≥0) * t / N
  have hr : Monotone r := fun _ _ hab =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (zero_le : 0 ≤ t))
      (zero_le : 0 ≤ (N : ℝ≥0))
  have hr_step (j : ℕ) : r j + t / N = ((j : ℝ≥0) + 1) * t / N := by
    rw [add_mul, one_mul, add_div]
  let Δ (j : Fin N) (ω : Ω) := meshIncrement G t N j ω
  let Δt (j : Fin N) (ω : Ω) := meshIncrement (fun s ω => (G s ω)ᵀ) t N j.rev ω
  have hi : iIndepFun Δ P := by
    simpa only [Δ, meshIncrement, r, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (hG.indepIncrements.nat hr).precomp (g := fun j : Fin N => (j : ℕ)) Fin.val_injective
  have hit : iIndepFun Δt P := by
    simpa only [Δt, meshIncrement, r, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (hGt.indepIncrements.nat hr).precomp (g := fun j : Fin N => (j.rev : ℕ))
        (Fin.val_injective.comp Fin.rev_injective)
  have hl (j : Fin N) : IdentDistrib (Δt j) (Δ j) P P := by
    have h := (hGt.shift (r j.rev)).identDistrib_fdd (hG.shift (r j))
      (fun _ : Fin 1 => t / N)
    simpa only [Δt, Δ, Function.comp_def, meshIncrement, hr_step, r] using
      h.comp (measurable_pi_apply (0 : Fin 1))
  let f (z : Fin N → Matrix (Fin d) (Fin d) ℝ) :=
    (List.ofFn fun j => 1 + z j).prod
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hf : Measurable f := by
    simpa only [f, List.map_ofFn, Function.comp_def] using
      (List.measurable_fun_prod (List.ofFn fun j : Fin N =>
        fun z : Fin N → Matrix (Fin d) (Fin d) ℝ => 1 + z j) fun g hg => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
        exact (measurable_pi_apply j).const_add 1)
  have h := (IdentDistrib.pi hl hit hi).comp hf
  convert h using 1
  · funext ω
    rw [transpose_eulerProductRight, eulerProduct]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
        List.getElem_ofFn, Δt, Fin.val_rev, one_smul]
      rw [Nat.sub_sub, Nat.add_comm 1 j]
  · funext ω
    rw [eulerProductRight]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Δ]

/-- For each fixed `t`, `𝐅_tᵗ` has the law of `𝐅_t`. -/
theorem IsSlBrownian.identDistrib_transpose_brownianSL_apply (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (t : ℝ≥0) :
    IdentDistrib (fun ω => (brownianSL hG t ω)ᵀ) (brownianSL hG t) P P := by
  have h := (brownianSL_spec hG t).1
  have ht : TendstoInL2 P (fun n ω => (eulerProductRight G t (2 ^ n) ω)ᵀ) atTop
      (fun ω => (brownianSL hG t ω)ᵀ) :=
    ⟨fun i j => h.1 j i, fun i j => h.2 j i⟩
  exact ht.identDistrib h fun n => identDistrib_transpose_eulerProductRight hd hG t (2 ^ n)

end MatrixChaos
