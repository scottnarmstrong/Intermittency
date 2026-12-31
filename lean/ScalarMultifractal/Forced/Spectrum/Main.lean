module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Exponents.Conventions.Real
import QuenchedIntermittency.Frozen.inviscidExponents_wellDefined
import ScalarMultifractal.Dimension.Lower.Exponent
import ScalarMultifractal.Forced.Exponents.Main
import ScalarMultifractal.Forced.LowerLimit.Main
import ScalarMultifractal.Forced.Spectrum.Dimension
import ScalarMultifractal.Forced.Spectrum.Event
import ScalarMultifractal.Forced.Spectrum.Rates
import ScalarMultifractal.Forced.UpperRate.Main

/-!
# Spectrum and lower local dimension of the dissipation measure (Proposition 13.6(a), (b))

Source: `sections/14-forced.tex:177-211`. `μ_θ` is any family of finite measures which is the limit
in probability of the viscous dissipation of the forced scalar, as in Lemma 13.1. The upper bound in
(a) holds for the closed cells; it gives that all cell faces are null and (b); with Lemma 13.5(b) it
gives the limit in (a). Part (c) is `forcedScalar_dimensions_of_localDim`, whose last two hypotheses
are proved here.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency MatrixChaos
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- One realization, one order `q`: the limit in (a) from the upper rate for the closed cells, the
bounds of the mean gradients by the masses, and the lower rate `a` of the mean gradients of order
`2q`. -/
private theorem tendsto_logb_cellAvg {μ : Measure (Vec d)}
    (hfr : ∀ (c : Vec d) (n : ℤ), μ (frontier (cube c n)) = 0)
    {u : Vec d → ℝ} {x : Vec d} {m' : ℤ} {γ a q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hγ : γ ≤ 1 / 2)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cellAvg (cellIndex d (m' - N) m') (fun z ↦
      ((volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
        μ.real (closure (cube (x + latticePt (m' - N) z) (m' - N)))) ^ q) ≤
          (3 : ℝ) ^ ((a - γ * q + ε) * N))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ z ∈ cellIndex d (m' - N) m',
      (3 : ℝ) ^ (-(γ * N)) * vecNormSq (cubeFaceGrad (x + latticePt (m' - N) z) (m' - N) u) ≤
        (3 : ℝ) ^ (ε * N) * ((volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
          μ.real (closure (cube (x + latticePt (m' - N) z) (m' - N))) + (3 : ℝ) ^ (-((2 - γ) * N))))
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤
      cellAvg (cellIndex d (m' - N) m')
      (fun y ↦ vecNorm (cubeFaceGrad (x + latticePt (m' - N) y) (m' - N) u) ^ (2 * q))) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.logb 3 (cellAvg (cellIndex d (m' - N) m') fun z ↦
      (μ.real (cube (x + latticePt (m' - N) z) (m' - N)) /
        (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal) ^ q)) atTop
          (𝓝 (a - γ * q)) := by
  have hcl (c : Vec d) (n : ℤ) : μ.real (cube c n) / (volume (cube c n)).toReal =
      (volume (cube c n)).toReal⁻¹ * μ.real (closure (cube c n)) := by
    rw [measureReal_def, measureReal_def, measure_closure_of_null_frontier (hfr c n),
      div_eq_inv_mul]
  simp only [hcl]
  refine tendsto_logb_of_rates hup (lower_rate_of_bound (S := fun N ↦ cellIndex d (m' - N) m')
    (fun N ↦ finite_cellIndex d _ _)
    (R := fun N (z : Fin d → ℤ) ↦ (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
      μ.real (closure (cube (x + latticePt (m' - N) z) (m' - N))))
    (G := fun N (z : Fin d → ℤ) ↦ vecNormSq (cubeFaceGrad (x + latticePt (m' - N) z) (m' - N) u))
    (fun N z ↦ by positivity) (fun N z ↦ vecNormSq_nonneg _) hq ha hγ hL fun ε hε ↦ ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlow ε hε)] with N hN
  have hpow (v : Vec d) : vecNormSq v ^ q = vecNorm v ^ (2 * q) := by
    rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ vecNorm v from
      norm_nonneg _)]
    norm_num
  simp only [hpow]
  refine le_of_eq_of_le ?_ hN
  rw [Int.cast_natCast, mul_comm]

/-- An order `q > 1` close to one with `μ_q < t (q - 1)`, for `t` greater than the right derivative
at one. -/
private theorem exists_order {μe : ℝ → ℝ} {m t Q : ℝ}
    (h : Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m))
    (hm : m < t) (hQ : 1 < Q) : ∃ q : ℝ, 1 < q ∧ q ≤ Q ∧ μe q < t * (q - 1) := by
  obtain ⟨q, h1, h2⟩ := ((h.eventually_lt_const hm).and (Ioc_mem_nhdsGT hQ)).exists
  exact ⟨q, h2.1, h2.2, (div_lt_iff₀ (sub_pos.2 h2.1)).1 h1⟩

/-- **The deterministic data** of Proposition 13.6: one constant `c_♭`; for `c ≤ c_♭` and small `γ`,
`P = c (γh)^{-1/2} ≥ 4` and `μ_q = ξ_{2q} - γq` on `[1, P/2]`, with `0 < ξ_p < p/2`, and the slope
of `μ` at one is less than one. -/
private theorem exists_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let P : ℝ := c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ P ∧ ∀ μe : ℝ → ℝ, (∀ q ∈ Set.Icc 1 (P / 2), IsDissipationExponent M q (μe q)) →
      ∃ (ξe : ℝ → ℝ) (m : ℝ), (∀ p ∈ Set.Icc 2 P, IsInviscidExponent M p (ξe p) ∧ 0 < ξe p ∧
        ξe p < p / 2) ∧
        (∀ q ∈ Set.Icc 1 (P / 2), μe q = ξe (2 * q) - γ * q) ∧
        Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧ m < 1 := by
  obtain ⟨c₁, _, hc₁, -, H₁⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, _, hγ₂, hc₂, -, H₂⟩ := inviscidExponents_wellDefined d hd cstar hcstar κ hκ
  obtain ⟨γ₃, c₃, C, hγ₃, hc₃, hC, H₃⟩ := Dimension.Lower.exists_dissipationExponents d hd cstar
    hcstar κ hκ
  obtain ⟨γ₄, hγ₄, -, H₄⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), fun c hc ↦ ?_⟩
  obtain ⟨hcle₁, hcle₂, hcle₃⟩ : c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₃ := by simpa only [le_min_iff] using hc.2
  obtain ⟨γ₅, γ₆, hγ₆, hγ₆₅, -, H₁⟩ := H₁ c ⟨hc.1, hcle₁⟩
  have hC' : 0 < 1 / (2 * (1 + 2 * C)) := by positivity
  refine ⟨min (min γ₂ γ₃) (min (min γ₄ γ₆) (1 / (2 * (1 + 2 * C)))),
    lt_min (lt_min hγ₂ hγ₃) (lt_min (lt_min hγ₄ hγ₆) hC'), fun γ hγ hle M hM hrot ↦ ?_⟩
  intro P
  obtain ⟨⟨hle₂, hle₃⟩, ⟨hle₄, hle₆⟩, hle₇⟩ :
      (γ ≤ γ₂ ∧ γ ≤ γ₃) ∧ (γ ≤ γ₄ ∧ γ ≤ γ₆) ∧ γ ≤ 1 / (2 * (1 + 2 * C)) := by
        simpa only [le_min_iff] using hle
  obtain ⟨ξe, hiff, -, -, hbd, h4⟩ := (H₁ γ hγ (hle₆.trans hγ₆₅)).2 M hM hrot
  have h4P : 4 ≤ P := (h4 hle₆).1
  have hX : 0 < (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    pos_of_mul_pos_right (four_pos.trans_le h4P) hc.1.le
  have hP₂ : P ≤ c₂ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcle₂ hX.le
  have hP₃ : P ≤ c₃ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcle₃ hX.le
  refine ⟨h4P, fun μe hμe ↦ ?_⟩
  obtain ⟨-, H₂⟩ := H₂ γ hγ hle₂
  obtain ⟨-, H₃⟩ := H₃ γ hγ hle₃
  obtain ⟨μ₀, hμ₀, -, -, -, -, ⟨m, hm, -, -, hmle⟩, -⟩ := H₃ M hM hrot
  refine ⟨ξe, m, fun p hp ↦ ⟨(hiff p hp _).2 rfl, hbd p hp⟩, fun q hq ↦ ?_, hm.congr' ?_,
    hmle.trans_lt ?_⟩
  · exact (H₂ M hM hrot).2.2.1 q hq.1 (hq.2.trans (by linarith only [hP₂])) _ _ (hμe q hq)
      ((hiff (2 * q) ⟨by linarith only [hq.1], by linarith only [hq.2]⟩ _).2 rfl)
  · filter_upwards [Ioc_mem_nhdsGT (show 1 < P / 2 by linarith only [h4P])] with q hq
    rw [(hμ₀ q ⟨hq.1.le, hq.2.trans (by linarith only [hP₃])⟩).2 _ (hμe q ⟨hq.1.le, hq.2⟩)]
  · have h1 : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hγ, hd2]
    have h2 : 2 * C * γ * (blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * C * γ :=
      mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (H₄ γ hγ hle₄).1 (by norm_num))
    rw [le_div_iff₀ (by positivity)] at hle₇
    linarith only [h1, h2, hle₇]

/-- **Proposition 13.6(a), (b) with common constants.** Let `c ≤ c_♭`, `γ ≤ γ₀(c)`,
`P = c (γh)^{-1/2} ≥ 4`, let `μ_q`, `q ∈ [1, P/2]`, be the dissipation exponents
(`μ_q = ξ_{2q} - γq`; the same as in Theorem 3.1), and let `μ_θ` be a random finite measure with
`∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in probability as `ν ↓ 0`, for every `χ ∈ C_c^∞`.
* For every cube `U = x + □_{m'}`, `x ∈ ℝ^d` (in particular `x ∈ 3^{m'-2} ℤ^d` as printed), almost
  surely, for all real `q ∈ [1, P/2]` at once, the averages of `(μ_θ(Q̄)/|Q|)^q` over the cells of
  scale `m' - N` of `U` are at most `3^{(μ_q + ε)N}` for large `N`, and on `{μ_θ(U) > 0}`,
  `N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{m'-N}(U)} (μ_θ(Q)/|Q|)^q → μ_q`.
* Almost surely the faces of all cubes `c + □_n`, `c ∈ ℝ^d`, `n ∈ ℤ`, are `μ_θ`-null.
* Almost surely `dim_loc(μ_θ, x) ≥ d - μ'_+(1)` for `μ_θ`-almost every `x`;
  `m = μ'_+(1) = lim_{q↓1} μ_q/(q-1)`. -/
theorem forcedScalar_spectrum_and_localDim (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      let P : ℝ := c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ P ∧ ∀ μe : ℝ → ℝ, (∀ q ∈ Set.Icc 1 (P / 2), IsDissipationExponent M q (μe q)) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ)
        (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ IsFiniteMeasure (μθ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      (∀ (x : Vec d) (m' : ℤ), ∀ᵐ ω ∂M.P.toMeasure,
        (∀ q ∈ Set.Icc 1 (P / 2), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          cellAvg (cellIndex d (m' - N) m') (fun z ↦
          ((μθ ω).real (closure (cube (x + latticePt (m' - N) z) (m' - N))) /
            (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal) ^ q) ≤
              (3 : ℝ) ^ ((N : ℝ) * (μe q + ε))) ∧
        (0 < μθ ω (cube x m') → ∀ q ∈ Set.Icc 1 (P / 2),
          Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.logb 3 (cellAvg (cellIndex d (m' - N) m') fun z ↦
            ((μθ ω).real (cube (x + latticePt (m' - N) z) (m' - N)) /
              (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal) ^ q)) atTop (𝓝 (μe q)))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (c : Vec d) (n : ℤ), μθ ω (frontier (cube c n)) = 0) ∧
      ∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂μθ ω, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (μθ ω) x := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_exponents d hd cstar hcstar κ hκ
  obtain ⟨c₂, γ₂, hc₂, hγ₂, hγ₂', H₂⟩ := forcedScalar_upper_rates d hd cstar hcstar κ hκ
  obtain ⟨c₃, hc₃, H₃⟩ := forcedScalar_lower_rate d hd cstar hcstar κ hκ
  obtain ⟨γ₄, hγ₄, -, H₄⟩ := ae_eventually_cell_bounds d hd hcstar.1
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), fun c hc ↦ ?_⟩
  obtain ⟨hcle₁, hcle₂, hcle₃⟩ : c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₃ := by simpa only [le_min_iff] using hc.2
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ c ⟨hc.1, hcle₁⟩
  obtain ⟨γ₃, hγ₃, -, H₃⟩ := H₃ c ⟨hc.1, hcle₃⟩
  refine ⟨min (min γ₂ γ₁) (min γ₃ γ₄), lt_min (lt_min hγ₂ hγ₁) (lt_min hγ₃ hγ₄),
    (min_le_left _ _).trans ((min_le_left _ _).trans hγ₂'), fun γ hγ hle M hM hrot ↦ ?_⟩
  intro P
  obtain ⟨⟨hle₂, hle₁⟩, hle₃, hle₄⟩ : (γ ≤ γ₂ ∧ γ ≤ γ₁) ∧ γ ≤ γ₃ ∧
    γ ≤ γ₄ := by simpa only [le_min_iff] using hle
  obtain ⟨h4, H₁⟩ := H₁ γ hγ.1 hle₁ M hM hrot
  refine ⟨h4, fun μe hμe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim ↦ ?_⟩
  obtain ⟨ξe, m, hξ, hμξ, hm, hm1⟩ := H₁ μe hμe
  have h4' : 4 ≤ P := h4
  have hX : 0 < (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    pos_of_mul_pos_right (four_pos.trans_le h4') hc.1.le
  have hPle : P ≤ c₂ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcle₂ hX.le
  have h2q {q : ℝ} (hq : q ∈ Set.Icc 1 (P / 2)) : 2 * q ∈ Set.Icc 2 P :=
    ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  have hcell := (H₂ γ hγ hle₂ M hM hrot P hPle ξe (fun p hp ↦ (hξ p hp).1) lam hlam f hfc hf0 hf θ
    (hθ.mono fun ω h ↦ ⟨h.1, h.2.2⟩)).1
  have hbd := H₄ γ hγ hle₄ M hM hrot lam hlam f hfc hf0 hf θ μθ g hθ hg hlim
  -- the closed cells
  have hup (x : Vec d) (m' : ℤ) : ∀ᵐ ω ∂M.P.toMeasure, ∀ q ∈ Set.Icc 1 (P / 2), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (m' - N) m')
        (fun z ↦ ((volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
        (μθ ω).real (closure (cube (x + latticePt (m' - N) z) (m' - N)))) ^ q) ≤
          (3 : ℝ) ^ ((μe q + ε) * N) := by
    filter_upwards [hθ, hcell, hbd x m'] with ω ⟨hc, hfin, _⟩ h1 h2 q hq
    obtain ⟨-, h3, h5⟩ := hξ _ (h2q hq)
    rw [hμξ q hq]
    exact eventually_cellAvg_closed_le hd hc hq.1 h3.le (by linarith only [h5]) (b := 2 * (1 - γ))
      (by linarith only [hγ.2]) (h1 _ (h2q hq)) x m' fun ε hε ↦ (h2 ε hε).mono fun N h z hz ↦
        (h z hz).1
  have hup0 : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, ∀ q ∈ Set.Icc 1 (P / 2), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (k - N) k)
        (fun z ↦ ((volume (cube (latticePt (k - N) z.1) (k - N))).toReal⁻¹ *
        (μθ ω).real (closure (cube (latticePt (k - N) z.1) (k - N)))) ^ q) ≤
          (3 : ℝ) ^ ((μe q + ε) * N) := by
    simpa only [zero_add] using ae_all_iff.2 fun k : ℕ ↦ hup 0 k
  have hQ : 1 < P / 2 := by linarith only [h4']
  -- the faces
  have hnull : ∀ᵐ ω ∂M.P.toMeasure, ∀ (i : Fin d) (t : ℝ), μθ ω {y | y i = t} = 0 := by
    obtain ⟨q, hq, hqQ, hμq⟩ := exists_order hm hm1 hQ
    filter_upwards [hθ, hup0] with ω ⟨_, hfin, _⟩ h i t
    exact measure_hyperplane_eq_zero hq (by linarith only [hμq]) (fun k ↦ h k q ⟨hq.le, hqQ⟩) i t
  refine ⟨fun x m' ↦ ?_, hnull.mono fun ω h ↦ measure_frontier_cube_eq_zero h, m, hm, ?_⟩
  · filter_upwards [hup x m', hnull, hbd x m', H₃ γ hγ hle₃ M hM hrot ξe (fun p hp ↦ (hξ p hp).1)
      lam hlam f hfc hf0 hf
      θ μθ g hθ hg hlim x m'] with ω h1 h2 h3 h5
    refine ⟨fun q hq ε hε ↦ ?_, fun hpos q hq ↦ ?_⟩
    · simpa only [div_eq_inv_mul, mul_comm (_ : ℝ) (μe q + ε)] using h1 q hq ε hε
    · have h6 := h1 q hq
      rw [hμξ q hq] at h6 ⊢
      exact tendsto_logb_cellAvg (measure_frontier_cube_eq_zero h2) hq.1 (hξ _ (h2q hq)).2.1.le
        (by linarith only [hγ.2]) h6 (fun ε hε ↦ (h3 ε hε).mono fun N h z hz ↦ (h z hz).2)
          (h5 hpos _ (h2q hq))
  · filter_upwards [hθ, hup0, hnull] with ω ⟨_, hfin, _⟩ h1 h2
    refine ae_le_lowerLocalDim_of_rates h2 fun s hs ↦ ?_
    obtain ⟨q, hq, hqQ, hμq⟩ := exists_order hm (show m < d - s by linarith only [hs]) hQ
    exact ⟨q, μe q, hq, by linarith only [hμq], fun k ↦ h1 k q ⟨hq.le, hqQ⟩⟩

/-- A consequence of the statement for `c`, `γ` and the law holds with the same constants `c_♭` and
`γ₀(c)`. -/
private theorem constants_imp {cstar κ : ℝ}
    {A B : ∀ _ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 32 → ABKModel d → Prop}
    (h : ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
        IsRotationInvariant M →
        4 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧ A c γ hγ M) (hAB : ∀ c γ hγ M, A c γ hγ M →
          B c γ hγ M) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
        IsRotationInvariant M →
        4 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧ B c γ hγ M :=
  let ⟨cflat, h0, h⟩ := h
  ⟨cflat, h0, fun c hc ↦ let ⟨γ0, h1, h2, h⟩ := h c hc
    ⟨γ0, h1, h2, fun γ hγ hle M hM hrot ↦ (h γ hγ hle M hM hrot).imp_right (hAB c γ hγ M)⟩⟩

/-- **Proposition 13.6(a)** (`sections/14-forced.tex:180-183`), with the objects of
`forcedScalar_spectrum_and_localDim`: for every cube `U = x + □_{m'}`, almost surely, for all real
`q ∈ [1, P/2]` at once, the upper bound for the closed cells, and on `{μ_θ(U) > 0}`,
`N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{m'-N}(U)} (μ_θ(Q)/|Q|)^q → μ_q`. -/
theorem forcedScalar_dissipation_spectrum (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      let P : ℝ := c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ P ∧ ∀ μe : ℝ → ℝ, (∀ q ∈ Set.Icc 1 (P / 2), IsDissipationExponent M q (μe q)) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ)
        (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ IsFiniteMeasure (μθ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      ∀ (x : Vec d) (m' : ℤ), ∀ᵐ ω ∂M.P.toMeasure,
        (∀ q ∈ Set.Icc 1 (P / 2), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          cellAvg (cellIndex d (m' - N) m') (fun z ↦
          ((μθ ω).real (closure (cube (x + latticePt (m' - N) z) (m' - N))) /
            (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal) ^ q) ≤
              (3 : ℝ) ^ ((N : ℝ) * (μe q + ε))) ∧
        (0 < μθ ω (cube x m') → ∀ q ∈ Set.Icc 1 (P / 2),
          Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.logb 3 (cellAvg (cellIndex d (m' - N) m') fun z ↦
            ((μθ ω).real (cube (x + latticePt (m' - N) z) (m' - N)) /
              (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal) ^ q)) atTop (𝓝 (μe q))) :=
  constants_imp (forcedScalar_spectrum_and_localDim d hd cstar hcstar κ hκ)
    fun _ _ _ _ H μe h₁ lam h₂ f h₃ h₄ h₅
    θ μθ g h₆ h₇ h₈ ↦ (H μe h₁ lam h₂ f h₃ h₄ h₅ θ μθ g h₆ h₇ h₈).1

/-- **Proposition 13.6(b)** (`sections/14-forced.tex:184`), with the objects of
`forcedScalar_spectrum_and_localDim`: almost surely the faces of all cubes are `μ_θ`-null; almost
surely `dim_loc(μ_θ, x) ≥ d - μ'_+(1)` for `μ_θ`-almost every `x`. -/
theorem forcedScalar_lowerLocalDim (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      let P : ℝ := c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ P ∧ ∀ μe : ℝ → ℝ, (∀ q ∈ Set.Icc 1 (P / 2), IsDissipationExponent M q (μe q)) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ)
        (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ IsFiniteMeasure (μθ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (c : Vec d) (n : ℤ), μθ ω (frontier (cube c n)) = 0) ∧
      ∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂μθ ω, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (μθ ω) x :=
  constants_imp (forcedScalar_spectrum_and_localDim d hd cstar hcstar κ hκ)
    fun _ _ _ _ H μe h₁ lam h₂ f h₃ h₄ h₅
    θ μθ g h₆ h₇ h₈ ↦ (H μe h₁ lam h₂ f h₃ h₄ h₅ θ μθ g h₆ h₇ h₈).2

end ScalarMultifractal.Forced
