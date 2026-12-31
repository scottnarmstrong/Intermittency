module

public import IntermittentField.Inviscid.MeasureProps.Pos.Dense
import IntermittentField.Inviscid.MeasureProps.Pos.Basic
import IntermittentField.Inviscid.MeasureProps.Props.Psd

/-!
# From a countable family of test functions to all of `C_c^∞(D)` (sup norm)

Pathwise (`ivpos_extend`): let `Φ_ξ(χ) = ξ · (∫ χ dμ) ξ` and `J_ξ(χ) = lim_n ∫ χ dq^{ν_n}_ξ`. If `μ_ω(E)` is
positive semidefinite for every Borel `E` and `Φ_ξ = J_ξ` on a countable dense family, then `Φ_ξ = J_ξ` on all
test functions. Both sides are controlled in the sup norm of `χ - f`: `Φ` by the finite measure
`E ↦ ξ · μ(E) ξ` (`ivpos_quad_measure`), `J` by the cutoff `ψ_m` and monotonicity of the energies
(`ivpos_limit_le`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- `ξ · μ(·) ξ` is a finite measure when all `μ(E)` are positive semidefinite; integrals of continuous
functions against `μ` (carried by the compact `D̄`) are integrals against it. -/
theorem ivpos_quad_measure {m : VectorMeasure (Vec d) (Mat d)} (hP : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hm : ∀ E, MeasurableSet E → m E = m (E ∩ closure (cube (0 : Vec d) 0))) (ξ : Vec d) :
    ∃ ρ : Measure (Vec d), IsFiniteMeasure ρ ∧
      (∀ E, MeasurableSet E → ρ.real E = vecDot ξ (matVecMul (m E) ξ)) ∧
      ∀ g : Vec d → ℝ, Continuous g → vecDot ξ (matVecMul (∫ᵛ x, g x ∂•m) ξ) = ∫ x, g x ∂ρ := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  obtain ⟨ρ, hρ, hreal, hint⟩ := ivpos_exists_measure
    (m.mapRange (ivprop_quad ξ).toAddMonoidHom (ivprop_quad ξ).continuous) fun E hE ↦ by
      show 0 ≤ ivprop_quad ξ (m E)
      simpa [ivprop_quad_apply] using (hP E hE).dotProduct_mulVec_nonneg ξ
  exact ⟨ρ, hρ, fun E hE ↦ (hreal E hE).trans rfl, fun g hg ↦ by
    rw [← hint, ← ivprop_comp_integral hK hm (ivprop_quad ξ) hg]; rfl⟩

variable [NeZero d]

/-- Monotonicity of the limits of the energies `∫ g dq^{ν_n}_ξ`. -/
theorem ivpos_limit_le (M : ABKModel d) (ν : ℕ → {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    {g h ψ : Vec d → ℝ} (hg : Continuous g) (hh : Continuous h) (hψ : Continuous ψ) {ε a b c : ℝ}
    (hle : ∀ x, g x ≤ h x + ε * ψ x)
    (ha : Tendsto (fun n ↦ ∫ x, g x ∂ivmeasB_q M (ν n) ω ξ) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ ∫ x, h x ∂ivmeasB_q M (ν n) ω ξ) atTop (𝓝 b))
    (hc : Tendsto (fun n ↦ ∫ x, ψ x ∂ivmeasB_q M (ν n) ω ξ) atTop (𝓝 c)) : a ≤ b + ε * c := by
  refine le_of_tendsto_of_tendsto' ha (hb.add (hc.const_mul ε)) fun n ↦ ?_
  simp only [ivmeasB_integral_q]
  rw [← integral_const_mul, ← integral_add (ivmeasB_integrable_q M _ ω ξ hh)
    ((ivmeasB_integrable_q M _ ω ξ hψ).const_mul ε)]
  refine integral_mono (ivmeasB_integrable_q M _ ω ξ hg) ((ivmeasB_integrable_q M _ ω ξ hh).add
    ((ivmeasB_integrable_q M _ ω ξ hψ).const_mul ε)) fun x ↦ ?_
  have := ivmeasB_f_nonneg M (ν n) ω ξ x
  nlinarith [hle x]

/-- **Extension from a countable dense family** (pathwise, sup norm). -/
theorem ivpos_extend (M : ABKModel d) (ν : ℕ → {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {m : VectorMeasure (Vec d) (Mat d)} (hP : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hm : ∀ E, MeasurableSet E → m E = m (E ∩ closure (cube (0 : Vec d) 0)))
    (J : Vec d → (Vec d → ℝ) → ℝ)
    (hQ : ∀ ξ χ, IvposTest χ → Tendsto (fun n ↦ ∫ x, χ x ∂ivmeasB_q M (ν n) ω ξ) atTop (𝓝 (J ξ χ)))
    (F : ℕ → Set (Vec d → ℝ))
    (hF : ∀ k, (∀ f ∈ F k, IvposTest f ∧ tsupport f ⊆ closedBall (0 : Vec d) (ivpos_radius k)) ∧
      ∀ χ, IvposTest χ → tsupport χ ⊆ closedBall (0 : Vec d) (ivpos_radius k) →
        ∀ ε > 0, ∃ f ∈ F k, ∀ x, |χ x - f x| ≤ ε)
    (hfix : ∀ k, ∀ f ∈ F k, ∀ ξ, vecDot ξ (matVecMul (∫ᵛ x, f x ∂•m) ξ) = J ξ f) :
    ∀ χ, IvposTest χ → ∀ ξ, vecDot ξ (matVecMul (∫ᵛ x, χ x ∂•m) ξ) = J ξ χ := by
  intro χ hχ ξ
  obtain ⟨k, hk⟩ := ivpos_exists_radius hχ
  obtain ⟨ψ, hψ, hψ01, hψ1⟩ := ivpos_cutoff (d := d) k
  obtain ⟨ρ, hρ, -, hint⟩ := ivpos_quad_measure hP hm ξ
  set C := ρ.real Set.univ + J ξ ψ
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have he : 0 < ε / (|C| + 1) := by positivity
  set e := ε / (|C| + 1)
  obtain ⟨f, hfF, hf⟩ := (hF k).2 χ hχ hk e he
  obtain ⟨hft, hfs⟩ := (hF k).1 f hfF
  have hpt x : |χ x - f x| ≤ e * ψ x := by
    by_cases hx : x ∈ closedBall (0 : Vec d) (ivpos_radius k)
    · rw [hψ1 x hx, mul_one]; exact hf x
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hk h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfs h))]
      simpa using mul_nonneg he.le (hψ01 x).1
  have hcχ := hχ.1.continuous
  have hcf := hft.1.continuous
  have hcψ := hψ.1.continuous
  have h1 := ivpos_limit_le M ν ω ξ hcχ hcf hcψ (ε := e) (fun x ↦ by linarith [(abs_le.1 (hpt x)).2])
    (hQ ξ χ hχ) (hQ ξ f hft) (hQ ξ ψ hψ)
  have h2 := ivpos_limit_le M ν ω ξ hcf hcχ hcψ (ε := e) (fun x ↦ by linarith [(abs_le.1 (hpt x)).1])
    (hQ ξ f hft) (hQ ξ χ hχ) (hQ ξ ψ hψ)
  have h3 : |∫ x, χ x ∂ρ - ∫ x, f x ∂ρ| ≤ e * ρ.real Set.univ := by
    rw [← integral_sub (hcχ.integrable_of_hasCompactSupport hχ.2.1)
      (hcf.integrable_of_hasCompactSupport hft.2.1)]
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := fun x ↦ χ x - f x) (C := e)
      (ae_of_all _ fun x ↦ by simpa using hf x)
  rw [Real.dist_eq, hint χ hcχ]
  have h4 := hfix k f hfF ξ
  rw [hint f hcf] at h4
  have h5 : |∫ x, χ x ∂ρ - J ξ χ| ≤ e * C := by
    rw [abs_le] at h3 ⊢
    constructor <;> nlinarith [h3.1, h3.2]
  refine h5.trans ?_
  calc e * C ≤ e * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) he.le
    _ ≤ ε := by
      rw [show e * |C| = ε * (|C| / (|C| + 1)) by simp only [e]; ring]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

end IntermittentField
