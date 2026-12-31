module

public import QuenchedIntermittency.Flat.Analytic.Step1.Estimate
public import QuenchedIntermittency.Flat.Analytic.Step1.Bridge

/-! # The Hölder bound of `u_g` from [SS, (2.4)] (`07-flat.tex`, Step 1)

`qiflatS1_bound_of_reg`: if the estimate (2.4) of SS holds for `a` on `D̄` with the prefactor `Λ`
(`QIS1Reg`), and the defect `Ẽ` is at most `λ`, then `u_g` has a continuous representative which vanishes
on `∂D` and satisfies `|v| ≤ C ‖g‖` and `|v x - v z| ≤ C ‖g‖ dist x z ^ θ`, `θ ≤ 1`, with `C = Λ d σ⁻¹ (λ d + P + d)`.
This is the bound `‖𝓡_k g‖_∞ + [𝓡_k g]_{C^{0,α}} ≤ C [g]`, with `Λ = C_reg 3^{(1-α)X/2}`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open SpontaneousStochasticity SpontaneousStochasticity.Holdercut
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The estimate [SS, (2.4)] on `Q̄`, for the field `a`, every `H^1_0(Q)` solution of `-∇·a∇u = ∇·G` with
`G` of finite `1/2`-Hölder seminorm, with the prefactor `Λ` and the exponent `θ`. -/
@[expose] def QIS1Reg (a : CoeffField d) (s Λ θ : ℝ) (Q : Set (Vec d)) : Prop :=
  ∀ G : Vec d → Vec d, holdercutDataSeminorm Q G < ⊤ → ∀ ψ : H10Function Q,
    IsDivFormWeakSolutionOn a Q ψ.toH1Function G →
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict Q] ψ.toFun ∧ ContinuousOn v (closure Q) ∧
        (∀ x ∈ closure Q \ Q, v x = 0) ∧ ∀ x ∈ closure Q, ∀ z ∈ closure Q,
          |v x - v z| ≤ Λ * holdercutEstimateDatum 0 0 s ψ.toFun G * euclideanDist x z ^ θ

theorem qiflatS1_dataSeminorm_le (g : Fin d → qiLittleHolder d) :
    holdercutDataSeminorm (cube (0 : Vec d) 0) (qiflatS1_field g) ≤ ENNReal.ofReal (d * ‖g‖) := by
  unfold holdercutDataSeminorm
  refine iSup₂_le fun x _ ↦ iSup₂_le fun z _ ↦ iSup_le fun hxz ↦ ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < euclideanDist x z := lt_of_le_of_ne (euclideanDist_nonneg _ _)
    (fun h ↦ hxz (euclideanDist_eq_zero_iff.1 h.symm))
  have hr : 0 < euclideanDist x z ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  rw [div_le_iff₀ hr]
  have h1 : dist (qiflatS1_field g x) (qiflatS1_field g z) ≤ ‖g‖ * euclideanDist x z ^ (1 / 2 : ℝ) := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    refine (qiflatS1_abs_field_sub_le g x z i).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
    exact Real.rpow_le_rpow dist_nonneg (qiflatS1_dist_le_euclideanDist x z) (by norm_num)
  calc _ ≤ d * dist (qiflatS1_field g x) (qiflatS1_field g z) := qiflatS1_euclideanDist_le _ _
    _ ≤ d * (‖g‖ * euclideanDist x z ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- The `L̲²(D)` seminorm only depends on the a.e. class. -/
private theorem qiflatS1_normalizedL2_congr {u w : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hw : MemLp w 2 (volume.restrict (cube (0 : Vec d) 0)))
    (h : u =ᵐ[volume.restrict (cube (0 : Vec d) 0)] w) :
    Algsuperdiff.Section4.Support.normalizedL2On (cube (0 : Vec d) 0) u =
      Algsuperdiff.Section4.Support.normalizedL2On (cube (0 : Vec d) 0) w := by
  rw [Algsuperdiff.Section4.Support.normalizedL2On_eq_toReal_eLpNorm_div hu,
    Algsuperdiff.Section4.Support.normalizedL2On_eq_toReal_eLpNorm_div hw, eLpNorm_congr_ae h]

variable [NeZero d]

/-- **Step 1 of Proposition 9.2, deterministic part.** If the estimate [SS, (2.4)] holds for `a` on `D̄`
with the prefactor `Λ` and the exponent `θ ≤ 1`, and `σ ‖u_h - v_h‖_{L^∞(D)} ≤ λ` on a set `S` of data
containing the unit ball of the seminorm, then `u_g` has a continuous representative `v`, zero on
`∂D`, with `|v| ≤ C ‖g‖` and `|v x - v z| ≤ C ‖g‖ dist x z ^ θ` on `D̄`, where
`C = Λ d σ⁻¹ (λ d + P + d)` and `P` depends only on `d`. -/
theorem qiflatS1_exists_bound :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {S : Set (Fin d → qiLittleHolder d)}, qiflatS1_ball d ⊆ S →
      ∀ {s : ℝ} (hs : 0 < s) {a : CoeffField d}
        (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) {Λ θ lam : ℝ}, 0 ≤ Λ → 0 < θ → θ ≤ 1 →
        0 ≤ lam → QIS1Reg a s Λ θ (cube (0 : Vec d) 0) →
        qiflatS1_E S s hs a ha ≤ ENNReal.ofReal lam → ∀ g : Fin d → qiLittleHolder d,
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] qiflatS1_sol a ha g ∧
          ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
          (∀ x ∈ closure (cube (0 : Vec d) 0) \ cube (0 : Vec d) 0, v x = 0) ∧
          (∀ x ∈ closure (cube (0 : Vec d) 0),
            |v x| ≤ Λ * d * s⁻¹ * (lam * d + P + d) * ‖g‖) ∧
          ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ z ∈ closure (cube (0 : Vec d) 0),
            |v x - v z| ≤ Λ * d * s⁻¹ * (lam * d + P + d) * ‖g‖ * dist x z ^ θ := by
  obtain ⟨P, hP0, hP⟩ := qiflatS1_exists_normalizedL2_sol_le (d := d)
  refine ⟨P, hP0, fun {S} hS s hs a ha Λ θ lam hΛ hθ hθ1 hlam hreg hE g ↦ ?_⟩
  obtain ⟨ψ, hψ1, hψ2⟩ := qiflatS1_exists_h10 a ha g
  have hfin : holdercutDataSeminorm (cube (0 : Vec d) 0) (qiflatS1_field g) < ⊤ :=
    (qiflatS1_dataSeminorm_le g).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := hreg _ hfin ψ hψ2
  have hK : 0 ≤ ‖g‖ := norm_nonneg g
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set K := ‖g‖ with hKdef
  -- the datum
  have hsemi : (holdercutDataSeminorm (cube (0 : Vec d) 0) (qiflatS1_field g)).toReal ≤ d * K :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (qiflatS1_dataSeminorm_le g)
  have hosc : SpontaneousStochasticity.Classical.normalizedCubeOscillation (cube (0 : Vec d) 0)
      ψ.toFun ≤ lam * (d * K) / s + s⁻¹ * P * K := by
    refine (qiflatS1_osc_le _ ψ.toH1Function.memL2).trans ?_
    rw [qiflatS1_normalizedL2_congr ψ.toH1Function.memL2 (qiflatS1_sol_memLp a ha g) hψ1]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := ε * s / (lam + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    refine (hP hS hs ha hlam hE g hδ0).trans ?_
    have h1 : lam * (qiflatS1_semi g + δ) / s ≤ lam * (d * K) / s + ε := by
      have := qiflatS1_semi_le g
      have h3 : lam * δ / s ≤ ε := by
        rw [hδ, ← mul_div_assoc, div_le_iff₀ hs]
        field_simp
        nlinarith
      calc lam * (qiflatS1_semi g + δ) / s = lam * qiflatS1_semi g / s + lam * δ / s := by ring
        _ ≤ lam * (d * K) / s + ε := by gcongr
    linarith
  have hdatum : holdercutEstimateDatum 0 0 s ψ.toFun (qiflatS1_field g) ≤
      s⁻¹ * (lam * d + P + d) * K := by
    unfold holdercutEstimateDatum
    simp only [Int.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
    rw [← qiflatS1_cube_eq_openCube]
    have := mul_le_mul_of_nonneg_left hsemi (inv_nonneg.2 hs.le)
    calc _ ≤ lam * (d * K) / s + s⁻¹ * P * K + s⁻¹ * (d * K) := add_le_add hosc this
      _ = s⁻¹ * (lam * d + P + d) * K := by field_simp
  have hC : 0 ≤ Λ * s⁻¹ * (lam * d + P + d) * K := by positivity
  have hmain : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ z ∈ closure (cube (0 : Vec d) 0),
      |v x - v z| ≤ Λ * (s⁻¹ * (lam * d + P + d) * K) * euclideanDist x z ^ θ := fun x hx z hz ↦
    (hv4 x hx z hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdatum hΛ)
      (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))
  refine ⟨v, hv1.trans hψ1, hv2, hv3, fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
  · obtain ⟨b, hb, hxb⟩ := qiflatS1_exists_boundary hx
    have h1 := hmain x hx b hb.1
    rw [hv3 b hb, sub_zero] at h1
    refine h1.trans ?_
    have h2 : euclideanDist x b ^ θ ≤ 1 := Real.rpow_le_one (euclideanDist_nonneg _ _) hxb hθ.le
    calc _ ≤ Λ * (s⁻¹ * (lam * d + P + d) * K) * 1 := by gcongr
      _ ≤ _ := by
        rw [mul_one]
        have : 0 ≤ Λ * (s⁻¹ * (lam * d + P + d) * K) := by positivity
        nlinarith
  · refine (hmain x hx z hz).trans ?_
    have h2 : euclideanDist x z ^ θ ≤ d * dist x z ^ θ := by
      calc _ ≤ ((d : ℝ) * dist x z) ^ θ := Real.rpow_le_rpow (euclideanDist_nonneg _ _)
            (qiflatS1_euclideanDist_le x z) hθ.le
        _ = (d : ℝ) ^ θ * dist x z ^ θ := Real.mul_rpow (by positivity) dist_nonneg
        _ ≤ d * dist x z ^ θ := by
          gcongr
          calc (d : ℝ) ^ θ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hθ1
            _ = d := Real.rpow_one _
    calc _ ≤ Λ * (s⁻¹ * (lam * d + P + d) * K) * (d * dist x z ^ θ) := by gcongr
      _ = _ := by ring

end QuenchedIntermittency.Flat
