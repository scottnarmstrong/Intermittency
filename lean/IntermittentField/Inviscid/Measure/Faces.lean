module

public import IntermittentField.Inviscid.Measure.Total
public import IntermittentField.Inviscid.Measure.Trace
public import IntermittentField.Inviscid.PreB.Energy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import IntermittentField.Inviscid.PreA.Moments

/-!
# Faces of `D`: pathwise, limit and moments of `τ(∂Q)` (Step 2 of Theorem 3.1(d), 07:258-262)

On `{X_ν ≤ j}`, uniformly over sup-balls `Q = B(c, r)`, `τ^ν(N_δ(∂Q)) ≤ C (1 + R_ν²) 3^{-(2α-1)j}` for `δ ≤ 3^{-j}`
(`ivmeasA_faces_pathwise`). Portmanteau for open sets (`ivmeasA_limit_open_le`, `ivmeasA_limit_null`): if
`∫ g dμ_i → ∫ g dλ` for continuous `g` and `μ_i(U) ≤ c` eventually, then `λ(U) ≤ c`; hence the limit trace does not charge `∂Q`
(`ivmeasA_faces_limit`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Set Metric
open scoped ENNReal

namespace IntermittentField

section

variable {d : ℕ} [NeZero d]

/-- Lemma 7.1(iv) for the trace: constants `C1, kC = 11, C_tail, C` fixing the depth `X_ν`, and for `C_reg ≥ C_tail`,
`γ` small, the cell bound `∫⁻_{B(x,3^{-j}/2) ∩ D} dens ≤ C (1 + R_ν²) 3^{-(d-2+2α)j}` on `{X_ν ≤ j}`. -/
theorem ivmeasA_cell (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (C1 : ℝ) (Ctail C : ℝ), 2 ≤ C1 ∧ 1 ≤ Ctail ∧ 0 < C ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → Creg * Real.sqrt γ ≤ 1 / 4 ∧
        ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, ∀ ν : {v : ℝ // 0 < v},
          ∀ᵐ ω ∂M.P.toMeasure, ∀ j : ℕ,
            ivpre_X M (ivbridge_shellLaw M hM hc) ν C1 (ivpre_alpha Creg γ) 11 ω ≤ j →
            ∀ x ∈ Metric.ball (0 : Vec d) (1 / 2),
              ∫⁻ y in Metric.ball x ((3 : ℝ) ^ (-(j : ℤ)) / 2) ∩ Metric.ball (0 : Vec d) (1 / 2),
                ivmeasA_dens M ν ω y ≤
              ENNReal.ofReal (C * (1 + ivpre_R M ν ω ^ 2) *
                (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * ivpre_alpha Creg γ) * (j : ℝ))) := by
  obtain ⟨C1, C, hC1, -, hC, hcell⟩ := ivpre_cellEnergy d cstar hc 2
  obtain ⟨Ctail, hCt, hcell⟩ := hcell 11 le_rfl
  refine ⟨C1, Ctail, d * C, hC1, hCt, mul_pos (Nat.cast_pos.2 (NeZero.pos d)) hC, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γA, hγA, -, h⟩ := hcell Creg hCreg
  have hCr : 0 < Creg := by linarith
  refine ⟨min γA (1 / (16 * Creg ^ 2)), lt_min hγA (by positivity), fun γ hγ hγ' ↦ ?_⟩
  have hcap : Creg * Real.sqrt γ ≤ 1 / 4 := by
    have h1 : γ ≤ 1 / (16 * Creg ^ 2) := hγ'.trans (min_le_right _ _)
    calc Creg * Real.sqrt γ ≤ Creg * Real.sqrt (1 / (16 * Creg ^ 2)) := by gcongr
      _ = 1 / 4 := by
          rw [show (1 / (16 * Creg ^ 2) : ℝ) = (1 / (4 * Creg)) ^ 2 by field_simp; ring,
            Real.sqrt_sq (by positivity)]
          field_simp
  refine ⟨hcap, fun M hM ν ↦ ?_⟩
  have hα : 0 < ivpre_alpha Creg γ := by unfold ivpre_alpha; linarith
  filter_upwards [h γ hγ (hγ'.trans (min_le_left _ _)) M hM ν (ivpre_alpha Creg γ) hα le_rfl] with ω hω j hj x hx
  have hW : Metric.ball x ((3 : ℝ) ^ (-(j : ℤ)) / 2) ∩ Metric.ball (0 : Vec d) (1 / 2) =
      cube x (-(j : ℤ)) ∩ cube (0 : Vec d) 0 := by
    rw [ivmeasA_cube_zero]
    congr 1
    ext y
    simp [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
  rw [hW]
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ _).2
  set σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hσdef
  have hI (a : Fin d) := hω (Pi.single a 1) x (by rwa [ivmeasA_cube_zero]) j (by exact_mod_cast hj)
  have hint' (a : Fin d) : IntegrableOn (fun y ↦ ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y))
      (cube x (-(j : ℤ)) ∩ cube (0 : Vec d) 0) := by
    refine ((hI a).1.const_mul (1 / σ)).congr (ae_of_all _ fun y ↦ ?_)
    change 1 / σ * (ν.1 * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)) = _
    ring
  have hA (a : Fin d) : ∫⁻ y in cube x (-(j : ℤ)) ∩ cube (0 : Vec d) 0, ENNReal.ofReal (ν.1 / σ *
      vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)) ≤
      ENNReal.ofReal (C * (1 + ivpre_R M ν ω ^ 2) *
        (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * ivpre_alpha Creg γ) * (j : ℝ))) := by
    have hle := (hI a).2
    have h1 : vecNormSq (Pi.single a (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    rw [h1, mul_one] at hle
    have hR : (1 + 2 * homogErrorS (1 / 16) 1 0 0 (coeffField ν.1 0 ω).toFun σ) = ivpre_R M ν ω := rfl
    rw [hR] at hle
    rw [← ofReal_integral_eq_lintegral_ofReal (hint' a) (ae_of_all _ fun y ↦
      mul_nonneg (div_nonneg ν.2.le hσ.le) (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (fun y ↦ ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)) =
        fun y ↦ (1 / σ) * (ν.1 * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)) := by
      funext y; ring
    rw [e, integral_const_mul]
    calc 1 / σ * _ ≤ 1 / σ * (C * σ * (1 + ivpre_R M ν ω ^ 2) *
          3 ^ (-((d : ℝ) - 2 + 2 * ivpre_alpha Creg γ) * (j : ℝ))) := by
          gcongr
          exact hle
      _ = _ := by field_simp
  unfold ivmeasA_dens
  rw [lintegral_finsetSum' _ fun a _ ↦ (hint' a).1.aemeasurable.ennreal_ofReal]
  calc ∑ a, _ ≤ ∑ _a : Fin d, ENNReal.ofReal (C * (1 + ivpre_R M ν ω ^ 2) *
        (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * ivpre_alpha Creg γ) * (j : ℝ))) :=
        Finset.sum_le_sum fun a _ ↦ hA a
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

end

section

variable {d : ℕ} [NeZero d]

/-- **(e.inv.faces.pathwise)**: on `{X_ν ≤ j}`, for every cube `Q = B(c, r)` and `δ ≤ 3^{-j}`,
`τ^ν(N_δ(∂Q)) ≤ C (1 + R_ν²) 3^{-(2α-1)j}` (`α = 1 - C_reg √γ`). -/
theorem ivmeasA_faces_pathwise (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (C1 Ctail C : ℝ), 2 ≤ C1 ∧ 1 ≤ Ctail ∧ 0 < C ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → Creg * Real.sqrt γ ≤ 1 / 4 ∧
        ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, ∀ ν : {v : ℝ // 0 < v},
          ∀ᵐ ω ∂M.P.toMeasure, ∀ j : ℕ,
            ivpre_X M (ivbridge_shellLaw M hM hc) ν C1 (ivpre_alpha Creg γ) 11 ω ≤ j →
            ∀ (c : Vec d) (r : ℝ), 0 < r → ∀ δ : ℝ, δ ≤ (3 : ℝ) ^ (-(j : ℤ)) →
              ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ) ≤
                ENNReal.ofReal (C * (1 + ivpre_R M ν ω ^ 2) *
                  (3 : ℝ) ^ (-(2 * ivpre_alpha Creg γ - 1) * (j : ℝ))) := by
  obtain ⟨C1, Ctail, C, hC1, hCt, hC, h⟩ := ivmeasA_cell d cstar hc
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨C1, Ctail, 6 * d * 2 ^ d * C, hC1, hCt, by positivity, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γA, hγA, h⟩ := h Creg hCreg
  refine ⟨γA, hγA, fun γ hγ hγ' ↦ ⟨(h γ hγ hγ').1, fun M hM ν ↦ ?_⟩⟩
  filter_upwards [(h γ hγ hγ').2 M hM ν] with ω hω j hj c r hr δ hδ
  have hρ : (0 : ℝ) < (3 : ℝ) ^ (-(j : ℤ)) := by positivity
  have hρ1 : (3 : ℝ) ^ (-(j : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  unfold ivmeasA_tau
  rw [ivmeasA_cube_zero]
  refine (ivmeasA_nbhd_lintegral_le (ivmeasA_aemeasurable_dens M ν ω) hρ hρ1 (hω j hj) hr hδ).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have e1 : ((3 : ℝ) ^ (-(j : ℤ))) ^ (d - 1) = ((3 : ℝ) ^ ((d - 1) * j))⁻¹ := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm]
  have e2 : (3 : ℝ) ^ (-(2 * ivpre_alpha Creg γ - 1) * (j : ℝ)) = (3 : ℝ) ^ ((d - 1) * j) *
      (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * ivpre_alpha Creg γ) * (j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub (NeZero.pos d), Nat.cast_one]
    ring
  rw [e1, e2]
  field_simp

end

section

variable {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [HasOuterApproxClosed E]

/-- **Portmanteau, open sets**: if `∫ g dμ_i → ∫ g dλ` for every continuous `g` and
`μ_i U ≤ c` eventually, then `λ U ≤ c` for open `U`. -/
theorem ivmeasA_limit_open_le {F : Filter ℕ} [F.NeBot] {μ : ℕ → Measure E} [∀ i, IsFiniteMeasure (μ i)]
    {lam : Measure E} [IsFiniteMeasure lam]
    (hlim : ∀ g : E → ℝ, Continuous g → Tendsto (fun i ↦ ∫ x, g x ∂μ i) F (𝓝 (∫ x, g x ∂lam)))
    {U : Set E} (hU : IsOpen U) {c : ℝ} (hc : ∀ᶠ i in F, (μ i).real U ≤ c) : lam.real U ≤ c := by
  have hC : IsClosed Uᶜ := hU.isClosed_compl
  let f : ℕ → E → ℝ := fun n x ↦ 1 - (hC.apprSeq n x : ℝ)
  have hfc (n) : Continuous (f n) := continuous_const.sub (by fun_prop)
  have hf1 (n) (x) : f n x ≤ U.indicator (1 : E → ℝ) x := by
    by_cases hx : x ∈ U
    · simp only [f, indicator_of_mem hx, Pi.one_apply]
      linarith [NNReal.coe_nonneg (hC.apprSeq n x)]
    · simp only [f, indicator_of_notMem hx, sub_nonpos, HasOuterApproxClosed.apprSeq_apply_eq_one hC n (show x ∈ Uᶜ from hx)]
      simp
  have hf0 (n) (x) : 0 ≤ f n x := by
    have := HasOuterApproxClosed.apprSeq_apply_le_one hC n x
    simp only [f, sub_nonneg]; exact_mod_cast this
  have hbound (n) : ∫ x, f n x ∂lam ≤ c := by
    refine le_of_tendsto (hlim _ (hfc n)) ?_
    filter_upwards [hc] with i hi
    refine le_trans ?_ hi
    have hb : ∀ x, ‖f n x‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_of_nonneg (hf0 n x)]
      have := HasOuterApproxClosed.apprSeq_apply_le_one hC n x
      have h2 : (0 : ℝ) ≤ hC.apprSeq n x := NNReal.coe_nonneg _
      simp only [f]; linarith
    calc ∫ x, f n x ∂μ i ≤ ∫ x, U.indicator (1 : E → ℝ) x ∂μ i := by
          refine integral_mono (Integrable.of_bound (hfc n).aestronglyMeasurable 1
            (Eventually.of_forall hb)) ?_ (hf1 n)
          exact (integrable_const (1 : ℝ)).indicator hU.measurableSet
      _ = (μ i).real U := by rw [integral_indicator_one hU.measurableSet]
  have hconv : Tendsto (fun n ↦ ∫ x, f n x ∂lam) atTop (𝓝 (∫ x, U.indicator (1 : E → ℝ) x ∂lam)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ (hfc n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (hf0 n x)]
      have h2 : (0 : ℝ) ≤ hC.apprSeq n x := NNReal.coe_nonneg _
      simp only [f]; linarith
    · have h := (NNReal.continuous_coe.tendsto _).comp ((tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hC)) x)
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      have hv : U.indicator (1 : E → ℝ) x = 1 - ((Uᶜ.indicator (fun _ ↦ (1 : NNReal)) x : NNReal) : ℝ) := by
        by_cases hx : x ∈ U <;> simp [hx]
      rw [hv]; exact h'
  rw [integral_indicator_one hU.measurableSet] at hconv
  exact le_of_tendsto' hconv hbound

/-- **Null boundaries**: if every `ε > 0` admits an open `U ⊇ S` with `μ_i U ≤ ε` eventually, then
`λ S = 0` (for `λ` the weak limit of the finite measures `μ_i`). -/
theorem ivmeasA_limit_null {F : Filter ℕ} [F.NeBot] {μ : ℕ → Measure E} [∀ i, IsFiniteMeasure (μ i)]
    {lam : Measure E} [IsFiniteMeasure lam]
    (hlim : ∀ g : E → ℝ, Continuous g → Tendsto (fun i ↦ ∫ x, g x ∂μ i) F (𝓝 (∫ x, g x ∂lam)))
    {S : Set E}
    (h : ∀ ε > 0, ∃ U : Set E, IsOpen U ∧ S ⊆ U ∧ ∀ᶠ i in F, (μ i).real U ≤ ε) : lam S = 0 := by
  have hz : lam.real S ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨U, hU, hSU, hev⟩ := h ε hε
    have := ivmeasA_limit_open_le hlim hU hev
    linarith [measureReal_mono (μ := lam) hSU (measure_ne_top lam U)]
  exact (measureReal_eq_zero_iff (measure_ne_top lam S)).1 (le_antisymm hz measureReal_nonneg)

end

section

variable {d : ℕ} [NeZero d]

/-- **(e.inv.faces.limit)**: almost surely, for every filter `F` along which `X_{ν_i} ≤ J` and
`R²_{ν_i} ≤ B` eventually and every weak limit `τ` of the traces `τ^{ν_i}`, `τ(∂Q) = 0` for all cubes `Q`. -/
theorem ivmeasA_faces_limit (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (C1 Ctail : ℝ), 2 ≤ C1 ∧ 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, ∀ ν : ℕ → {v : ℝ // 0 < v},
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (F : Filter ℕ) [F.NeBot] (J : ℕ) (B : ℝ),
            (∀ᶠ i in F, ivpre_X M (ivbridge_shellLaw M hM hc) (ν i) C1 (ivpre_alpha Creg γ) 11 ω ≤ J ∧
              ivpre_R M (ν i) ω ^ 2 ≤ B) →
            ∀ lam : Measure (Vec d), IsFiniteMeasure lam →
              (∀ g : Vec d → ℝ, Continuous g →
                Tendsto (fun i ↦ ∫ x, g x ∂ivmeasA_trace M (ν i) ω) F (𝓝 (∫ x, g x ∂lam))) →
              ∀ (c : Vec d) (r : ℝ), 0 < r → lam (frontier (ball c r)) = 0 := by
  obtain ⟨C1, Ctail, C, hC1, hCt, hC, h⟩ := ivmeasA_faces_pathwise d cstar hc
  refine ⟨C1, Ctail, hC1, hCt, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γA, hγA, h⟩ := h Creg hCreg
  refine ⟨γA, hγA, fun γ hγ hγ' M hM ν ↦ ?_⟩
  have hcap := (h γ hγ hγ').1
  have hα : (3 : ℝ) / 4 ≤ ivpre_alpha Creg γ := by unfold ivpre_alpha; linarith
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ i, ∀ j : ℕ,
      ivpre_X M (ivbridge_shellLaw M hM hc) (ν i) C1 (ivpre_alpha Creg γ) 11 ω ≤ j →
      ∀ (c : Vec d) (r : ℝ), 0 < r → ∀ δ : ℝ, δ ≤ (3 : ℝ) ^ (-(j : ℤ)) →
        ivmeasA_tau M (ν i) ω (ivmeasA_nbhd c r δ) ≤
          ENNReal.ofReal (C * (1 + ivpre_R M (ν i) ω ^ 2) *
            (3 : ℝ) ^ (-(2 * ivpre_alpha Creg γ - 1) * (j : ℝ))) :=
    ae_all_iff.2 fun i ↦ (h γ hγ hγ').2 M hM (ν i)
  filter_upwards [hall] with ω hω F _ J B hFB lam hlam hlim c r hr
  have hexp : (0 : ℝ) < 2 * ivpre_alpha Creg γ - 1 := by linarith
  have htend : Tendsto (fun j : ℕ ↦ C * (1 + B) * (3 : ℝ) ^ (-(2 * ivpre_alpha Creg γ - 1) * (j : ℝ)))
      atTop (𝓝 0) := by
    have h3 : ((3 : ℝ) ^ (-(2 * ivpre_alpha Creg γ - 1))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) h3).const_mul
      (C * (1 + B))
    simpa [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] using this
  refine ivmeasA_limit_null (μ := fun i ↦ ivmeasA_trace M (ν i) ω) hlim ?_
  intro ε hε
  obtain ⟨j, hj⟩ := ((htend.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop J)).exists
  have hjpos : (0 : ℝ) < (3 : ℝ) ^ (-(j : ℤ)) := by positivity
  refine ⟨ivmeasA_nbhd c r ((3 : ℝ) ^ (-(j : ℤ))), Metric.isOpen_thickening,
    Metric.self_subset_thickening hjpos _, ?_⟩
  filter_upwards [hFB] with i hi
  have hb := hω i j (hi.1.trans hj.2) c r hr _ le_rfl
  have hmeas : MeasurableSet (ivmeasA_nbhd c r ((3 : ℝ) ^ (-(j : ℤ)))) :=
    Metric.isOpen_thickening.measurableSet
  rw [Measure.real, ivmeasA_trace_apply M (ν i) ω hmeas]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb) ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine le_trans ?_ hj.1.le
  have : (0 : ℝ) ≤ (3 : ℝ) ^ (-(2 * ivpre_alpha Creg γ - 1) * (j : ℝ)) := by positivity
  gcongr
  linarith [hi.2]

end

end IntermittentField
