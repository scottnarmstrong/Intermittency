module

public import IntermittentField.Inviscid.MeasureProps.Pos.Identity
import IntermittentField.Inviscid.Sobolev.Crit.Zero
import IntermittentField.Inviscid.Balance.Event.Prob
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar

/-!
# Theorem 3.1(d): positivity (clause 3) and positive definiteness (clause 4)

Step 6 of the proof (07:280-282). On the almost sure event of the interior identity
(`ivpos_identity`), of `Ω₂` (`ivbalEvent_ae`) and of the existence of the inviscid limits
(`existsUnique_isInviscidLimit`): if `ξ · μ(V) ξ = 0` for a connected open `V ⊆ D`, then `μ_ξ = ξ · μ ξ` charges
no set in `V`, so `𝓘_ξ(χ) = σ₀ ∫ χ dμ_ξ = 0` for every `χ ∈ C_c^∞(V)`, and `u_ξ` is constant on `V` by rigidity
(`ivsob_const_of_energy_zero`). For `ξ ≠ 0`, `u_ξ` is continuous with boundary values `ℓ_ξ` so is not constant on `D`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- For `ξ ≠ 0` the inviscid limit is not constant on `D`: it is continuous and equals `ℓ_ξ` off `D`. -/
theorem ivpos_not_const {ξ : Vec d} (hξ : ξ ≠ 0) {ω : ℤ → ShellField d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) : ¬ ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) 0, u x = a := by
  rintro ⟨a, ha⟩
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set x₀ : Vec d := (1 / (2 * ‖ξ‖)) • ξ with hx₀
  have hnorm : ‖x₀‖ = 1 / 2 := by
    rw [hx₀, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hcl : ∀ y : Vec d, ‖y‖ = 1 / 2 → u y = a ∧ y ∉ cube (0 : Vec d) 0 := fun y hy ↦ by
    have hy1 : y ∉ cube (0 : Vec d) 0 := by
      rw [ivmeasA_cube_zero, mem_ball_zero_iff]; rw [hy]; exact lt_irrefl _
    refine ⟨?_, hy1⟩
    have : y ∈ closure (cube (0 : Vec d) 0) := by
      rw [ivmeasA_cube_zero, closure_ball _ (by norm_num)]; exact mem_closedBall_zero_iff.2 hy.le
    exact closure_minimal (fun z hz ↦ ha z hz) (isClosed_eq hu.1 continuous_const) this
  obtain ⟨h1, h1'⟩ := hcl x₀ hnorm
  obtain ⟨h2, h2'⟩ := hcl (-x₀) (by rw [norm_neg, hnorm])
  have e1 := hu.2.1 _ h1'
  have e2 := hu.2.1 _ h2'
  have : vecDot ξ x₀ = 0 := by
    simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at e2 ⊢
    simp only [vecDot] at e1
    linarith
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := Function.ne_iff.1 hξ
  have hpos : 0 < vecDot ξ x₀ := by
    simp only [vecDot, hx₀, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · have : 0 ≤ 1 / (2 * ‖ξ‖) := by positivity
      nlinarith [mul_self_nonneg (ξ j)]
    · have : 0 < 1 / (2 * ‖ξ‖) := by positivity
      have := mul_self_pos.2 hi
      nlinarith
  linarith

/-- **Positivity on a connected open `V ⊆ D`, pathwise**. -/
theorem ivpos_pathwise (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1)) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀)
    (hU : ∀ ξ, ∃! u, IsInviscidLimit 0 ξ ω u) {m : VectorMeasure (Vec d) (Mat d)}
    (hP : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hm : ∀ E, MeasurableSet E → m E = m (E ∩ closure (cube (0 : Vec d) 0)))
    (hid : ∀ χ : Vec d → ℝ, IvposTest χ → ∀ ξ : Vec d,
      vecDot ξ (matVecMul (∫ᵛ x, χ x ∂•m) ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ)
    {V : Set (Vec d)} (hV : IsOpen V) (hVc : IsConnected V) (hVD : V ⊆ cube (0 : Vec d) 0) (ξ : Vec d)
    (hnc : ¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) : 0 < vecDot ξ (matVecMul (m V) ξ) := by
  obtain ⟨ρ, hρ, hreal, hint⟩ := ivpos_quad_measure hP hm ξ
  by_contra hle
  have h0 : ρ V = 0 := by
    have h1 : ρ.real V = 0 := le_antisymm ((hreal V hV.measurableSet).trans_le (not_lt.1 hle))
      measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h1
  refine hnc (ivsob_const_of_energy_zero M hγ σ₀ hσ hω (hU ξ) hV hVD hVc fun χ hχ hc hs _ ↦ ?_)
  have h1 := hid χ ⟨hχ, hc, hs.trans hVD⟩ ξ
  rw [hint χ hχ.continuous, integral_eq_zero_of_ae (f := χ) ?_] at h1
  · exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero σ₀.2.ne')
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)

/-- **Theorem 3.1(d), clauses 3 and 4**: for `γ ≤ γ_A` and every energy measure `μ`, almost surely
`ξ · μ(V) ξ > 0` for every connected open `V ⊆ D` and every `ξ` with `u⁰_0[ξ]` not constant on `V`, and
`μ(D)` is positive definite. -/
theorem ivpos_clauses (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), IsOpen V → IsConnected V → V ⊆ cube 0 0 →
        ∀ ξ : Vec d, (¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) →
          0 < vecDot ξ (matVecMul (μ ω V) ξ)) ∧
      (∀ᵐ ω ∂M.P.toMeasure, (μ ω (cube 0 0)).PosDef) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hident⟩ := ivpos_identity d hd cstar hcstar
  obtain ⟨γ₂, h₂, hev⟩ := ivbalEvent_ae d hd cstar hcstar.1
  obtain ⟨γ₃, h₃, hlim⟩ := existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γ₄, h₄, hσex⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (1 / 32), lt_min (lt_min (lt_min h₁ h₂) (lt_min h₃ h₄))
    (by norm_num), fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨l₁, l₂⟩, l₃, l₄⟩, l₅⟩ := hle
  choose s₀ hs₀ using fun m ↦ (hσex γ hγ l₄ M hM hrot m).exists
  have hs := fun m ↦ (hs₀ m).2
  set σ₀ : {v : ℝ // 0 < v} := ⟨s₀ 0, (hs₀ 0).1⟩ with hσ₀
  have hσt := hs 0
  have hMγ : M.gamma = γ := hM.1
  have c3 : ∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), IsOpen V → IsConnected V → V ⊆ cube 0 0 →
      ∀ ξ : Vec d, (¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) →
        0 < vecDot ξ (matVecMul (μ ω V) ξ) := by
    filter_upwards [hident γ hγ l₁ M hM hrot μ hμ s₀ hs σ₀ rfl, hev γ hγ l₂ M hM hrot s₀ hs σ₀ rfl,
      hlim γ hγ l₃ M hM hrot] with ω hid hω hU V hV hVc hVD ξ hnc
    exact ivpos_pathwise M ⟨by rw [hMγ]; exact hγ, by rw [hMγ]; exact l₅⟩ σ₀ hσt hω (fun ξ ↦ hU 0 ξ)
      hid.1 (hμ.1 ω) hid.2 hV hVc hVD ξ hnc
  refine ⟨c3, ?_⟩
  filter_upwards [c3, hident γ hγ l₁ M hM hrot μ hμ s₀ hs σ₀ rfl, hlim γ hγ l₃ M hM hrot] with ω h3 hid hU
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨(hid.1 _ (cube_isDomain (0 : Vec d) 0).1.measurableSet).1,
    fun ξ hξ ↦ h3 _ (cube_isDomain (0 : Vec d) 0).1 ?_ subset_rfl ξ ?_⟩
  · rw [ivmeasA_cube_zero]; exact (convex_ball _ _).isConnected (nonempty_ball.2 (by norm_num))
  · exact ivpos_not_const hξ (ivbal_inviscidSolution_spec (hU 0 ξ))

end IntermittentField
