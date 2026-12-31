module

public import IntermittentField.Second.Dirichlet.Skew

/-! # Weak identities against `C_c^∞(D)` extend to every `H¹₀(D)` test

`sections/10-second.tex:89` ("since `z₀₁ − z_c ∈ H¹₀(D)`"): if `Z ∈ H¹₀(D)` satisfies
`∫_D ∇Z · ∇φ = ∫_D f φ` for every `φ ∈ C_c^∞(D)`, with `f ∈ L²(D)`, then the identity holds with `φ`
replaced by any `u ∈ H¹₀(D)` (AZ's completion `ZeroTraceSobolev`). Proof: `u` has an `H10Function`
representative (`sodir_exists_h10`) whose `approx` sequence consists of such `φ`; both sides are
continuous under `L²` convergence (`sodir_lim_val`, `sodir_lim_grad`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- **Extension to all `H¹₀(D)` tests.** A weak identity `∫_D ∇Z · ∇φ = ∫_D f φ` against all
`φ ∈ C_c^∞(D)`, with `f ∈ L²(D)`, holds for every `u ∈ H¹₀(D)`. -/
theorem srh10_extend [NeZero d] (Z : ZeroTraceSobolev (cube (0 : Vec d) 0)) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)))
    (htest : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ cube (0 : Vec d) 0 →
      ∫ x in cube (0 : Vec d) 0, vecDot (sodirGrad Z x) (fun l ↦ fderiv ℝ φ x (Pi.single l 1)) =
        ∫ x in cube (0 : Vec d) 0, f x * φ x)
    (u : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    ∫ x in cube (0 : Vec d) 0, vecDot (sodirGrad Z x) (sodirGrad u x) =
      ∫ x in cube (0 : Vec d) 0, f x * ZeroTraceSobolev.toL2 u x := by
  obtain ⟨w, hw1, hw2⟩ := sodir_exists_h10 u
  have hG : MemLp (sodirGrad Z) 2 (volume.restrict (cube (0 : Vec d) 0)) := Lp.memLp _
  have hGl (l : Fin d) : MemLp (fun x ↦ sodirGrad Z x l) 2
      (volume.restrict (cube (0 : Vec d) 0)) := memLp_pi_iff.1 hG l
  have hint (l : Fin d) : Integrable (fun x ↦ sodirGrad Z x l * w.grad x l)
      (volume.restrict (cube (0 : Vec d) 0)) := (hGl l).integrable_mul (w.gradMemL2 l)
  have h1 : Filter.Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0,
      vecDot (sodirGrad Z x) (fun l ↦ fderiv ℝ (w.approx n) x (Pi.single l 1))) Filter.atTop
      (nhds (∫ x in cube (0 : Vec d) 0, vecDot (sodirGrad Z x) (w.grad x))) := by
    have e1 (n : ℕ) : ∫ x in cube (0 : Vec d) 0,
        vecDot (sodirGrad Z x) (fun l ↦ fderiv ℝ (w.approx n) x (Pi.single l 1)) =
        ∑ l, ∫ x in cube (0 : Vec d) 0, sodirGrad Z x l * sodirPd (w.approx n) l x := by
      rw [← integral_finsetSum]
      · rfl
      · exact fun l _ ↦ (hGl l).integrable_mul (sodir_memLp_of_continuous
          (sodir_continuous_pd ((w.approx_smooth n).of_le (by exact_mod_cast le_top)) l))
    have e2 : ∫ x in cube (0 : Vec d) 0, vecDot (sodirGrad Z x) (w.grad x) =
        ∑ l, ∫ x in cube (0 : Vec d) 0, sodirGrad Z x l * w.grad x l := by
      rw [← integral_finsetSum _ fun l _ ↦ hint l]
      rfl
    simp only [e1, e2]
    exact tendsto_finsetSum _ fun l _ ↦ sodir_lim_grad w l (hGl l)
  have h2 := sodir_lim_val w hf
  have h3 : ∀ n, ∫ x in cube (0 : Vec d) 0,
      vecDot (sodirGrad Z x) (fun l ↦ fderiv ℝ (w.approx n) x (Pi.single l 1)) =
      ∫ x in cube (0 : Vec d) 0, f x * w.approx n x := fun n ↦
    htest _ (w.approx_smooth n) (w.approx_hasCompactSupport n) (w.approx_support_subset n)
  simp only [h3] at h1
  have h4 := tendsto_nhds_unique h1 h2
  refine (integral_congr_ae ?_).symm.trans (h4.trans (integral_congr_ae ?_))
  · filter_upwards [hw2] with x hx
    rw [hx]
  · filter_upwards [hw1] with x hx
    rw [hx]
