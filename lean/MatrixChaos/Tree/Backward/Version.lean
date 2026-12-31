module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Brownian.Cont.Restart
import MatrixChaos.Brownian.Cont.Version
import MatrixChaos.Common.Ito.Exist.Conv
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Process.Exist.Drivers
import MatrixChaos.Tree.Backward.Clip

/-! # Continuous versions of the right Euler limits of a driver on `[0, Λ]`

`sections/06-pf-brownian.tex:12,71`. The right products `(1 + Δ_0) ⋯ (1 + Δ_{N-1})` of a Step-1
driver `D` on `[0, Λ]` converge in `L²` at every `s ≤ Λ`, and the limits have a version `Y`, measurable at
every time, continuous in time and constant after `Λ`. `Brownian.exists_continuousVersion_of_dyadicLimit` needs
drivers at all times: it is applied to the transpose of the extension `D(min · Λ)` (`Clip.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- `L²` convergence is stable under transposition. -/
theorem tendstoInL2_transpose {ι : Type*} {l : Filter ι} {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {L : Ω → Matrix (Fin d) (Fin d) ℝ} (h : TendstoInL2 P A l L) :
    TendstoInL2 P (fun n ω => (A n ω)ᵀ) l (fun ω => (L ω)ᵀ) :=
  ⟨fun i j => h.1 j i, fun i j => h.2 j i⟩

/-- Before the horizon the extension `D(min · Λ)` has the same Euler products as `D`. -/
private theorem eulerProd_clip {s : ℝ≥0} (hs : s ≤ Λ) (N : ℕ) (hN : N ≠ 0) (ω : Ω) :
    eulerProd (fun t ω => (D (min t Λ) ω)ᵀ) (uniformPartition s N) ω =
      eulerProd (fun t ω => (D t ω)ᵀ) (uniformPartition s N) ω := by
  rcases eq_zero_or_pos s with rfl | hs0
  · simp
  refine eulerProd_congr _ fun p hp => ?_
  have hπ := isPartition_uniformPartition hs0 (Nat.pos_of_ne_zero hN)
  have h1 := (hπ.le_of_mem (List.of_mem_zip hp).1).trans hs
  have h2 := (hπ.le_of_mem (List.mem_of_mem_tail (List.of_mem_zip hp).2)).trans hs
  simp only [min_eq_left h1, min_eq_left h2]

/-- **Continuous version of the right Euler limits.** -/
theorem IsEulerDriver.exists_continuousVersion_right (h : IsEulerDriver P Λ C₀ D Sig) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ (∀ t, Y t = Y (min t Λ)) ∧
      ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProductRight D s (2 ^ n)) atTop (Y s) := by
  have hT := h.transpose
  have hr := fun s T => hT.clip_restart s T
  have hH : ∀ t : ℝ≥0, ∃ H : Ω → Matrix (Fin d) (Fin d) ℝ, TendstoInL2 P (fun n : ℕ =>
      eulerProd (fun t ω => (D (min t Λ) ω)ᵀ) (uniformPartition t (2 ^ n))) atTop H := by
    intro t
    have := h.isProbabilityMeasure
    obtain ⟨L, hL⟩ := (hr 0 t).exists_limit_dyadic
    have e (n : ℕ) : eulerProd (fun r ω => (D (min (0 + r) Λ) ω)ᵀ - (D (min 0 Λ) ω)ᵀ)
        (uniformPartition t (2 ^ n)) = eulerProd (fun t ω => (D (min t Λ) ω)ᵀ)
          (uniformPartition t (2 ^ n)) :=
      Brownian.eulerProd_restart_zero (B := fun t ω => (D (min t Λ) ω)ᵀ) _
    exact ⟨L, by simpa only [eulerProduct_eq_eulerProd, one_smul, e] using hL⟩
  choose H hH using hH
  obtain ⟨Y', hm, hc, hae⟩ := Brownian.exists_continuousVersion_of_dyadicLimit
    (B := fun t ω => (D (min t Λ) ω)ᵀ) hr hH
  refine ⟨fun t ω => (Y' (min t Λ) ω)ᵀ,
    fun t => continuous_id.matrix_transpose.measurable.comp (hm _),
    fun ω => continuous_id.matrix_transpose.comp ((hc ω).comp (by fun_prop)),
    fun t => by simp only [min_assoc, min_self], fun s hs => ?_⟩
  show TendstoInL2 P _ atTop (fun ω => (Y' (min s Λ) ω)ᵀ)
  rw [min_eq_left hs]
  have h1 := tendstoInL2_congr_limit (hH s) (hae s).symm
  have h2 := tendstoInL2_transpose h1
  have e (n : ℕ) (ω : Ω) : (eulerProd (fun t ω => (D (min t Λ) ω)ᵀ) (uniformPartition s (2 ^ n)) ω)ᵀ =
      eulerProductRight D s (2 ^ n) ω := by
    rw [eulerProd_clip hs _ (by positivity), ← transpose_transpose (eulerProductRight D s _ ω),
      transpose_eulerProductRight, eulerProduct_eq_eulerProd]
    simp only [one_smul]
  simpa only [e] using h2

end MatrixChaos
