module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Process.Markov.KilledReal
import LagrangianIntermittency.Decay.Bind.Average
import LagrangianIntermittency.Decay.Fourier.High
import LagrangianIntermittency.Decay.Low.Bound
import LagrangianIntermittency.Decay.Mid.Bound
import LagrangianIntermittency.Decay.Semigroup.Short
import LagrangianIntermittency.Decay.Semigroup.Times
import LagrangianIntermittency.Invariance.Parameters.Asymptotics
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import IntermittentField.Inviscid.Cell.Cover
import SpontaneousStochasticity.Viscous.Exist.Representative

/-!
# Decay on functions of the cells along a sequence of models (Proposition 4.8)

`sections/12-decay.tex:6-83`, for the sign `+`: the constants of Steps 2–5, the choice
`R₁ = max{1, s₊} 3^K`, then `L`, `η` and `γ` along the sequence.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

/-- The errors of `e.decay.average` and `e.decay.mid` and `ℙ[𝒢ᶜ]` vanish with `γ`. -/
private theorem lldec_tendsto_errors {Ca c : ℝ} (hCa : 0 < Ca) (hc : 0 < c) (α β : ℝ) :
    Tendsto (fun x : ℝ ↦ 16 * Real.exp (-x⁻¹) + α * (32 * Real.exp (-(Ca * x *
      |Real.log x| ^ 6)⁻¹)) + β * Real.exp (-(c / x))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun x : ℝ ↦ Ca * x * |Real.log x| ^ 6) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (Invariance.ltpar_tendsto_rpow_mul_log (a := 1) (b := 6) one_pos
        (by norm_num)).const_mul Ca
      rw [mul_zero] at h
      refine h.congr fun x ↦ ?_
      rw [Real.rpow_one, mul_assoc]
      norm_cast
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
      have : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
      have := hx.1
      exact Set.mem_Ioi.2 (by positivity)
  have h3 : Tendsto (fun x : ℝ ↦ Real.exp (-(c / x))) (𝓝[>] 0) (𝓝 0) := by
    simp only [div_eq_mul_inv]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  have h4 : Tendsto (fun x : ℝ ↦ Real.exp (-(Ca * x * |Real.log x| ^ 6)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_inv_nhdsGT_zero.comp h2)
  simpa only [mul_zero, add_zero] using
    ((h1.const_mul 16).add ((h4.const_mul 32).const_mul α)).add (h3.const_mul β)

/-- The choice of `L = 2ℓ` (12:82): the terms `3^{−ℓ}` and `3^{−14ℓ}` are small, and `ℓ` is above
the thresholds of Steps 2 and 3. -/
private theorem lldec_exists_level {sminus Ccell A B η : ℝ} (hs : 0 < sminus) (hη : 0 < η) :
    ∃ ℓ : ℕ, Ccell ≤ (9 : ℝ) ^ ℓ ∧ 2 ≤ sminus * (9 : ℝ) ^ ℓ ∧
      A * (3 : ℝ) ^ (-(ℓ : ℤ)) + B * (3 : ℝ) ^ (-(7 * ((2 * ℓ : ℕ) : ℤ))) ≤ η := by
  have h9 : Tendsto (fun ℓ : ℕ ↦ (9 : ℝ) ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h3 : Tendsto (fun ℓ : ℕ ↦ ((3 : ℝ)⁻¹) ^ ℓ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h14 : Tendsto (fun ℓ : ℕ ↦ (((3 : ℝ)⁻¹) ^ 14) ^ ℓ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h := (h3.const_mul A).add (h14.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h
  obtain ⟨ℓ, h1, h2, h3⟩ := ((h9.eventually_ge_atTop Ccell).and
    ((h9.eventually_ge_atTop (2 / sminus)).and (h.eventually_le_const hη))).exists
  refine ⟨ℓ, h1, (div_le_iff₀' hs).1 h2, le_of_eq_of_le ?_ h3⟩
  have e1 : (3 : ℝ) ^ (-(ℓ : ℤ)) = ((3 : ℝ)⁻¹) ^ ℓ := by rw [zpow_neg, zpow_natCast, inv_pow]
  have e2 : (3 : ℝ) ^ (-(7 * ((2 * ℓ : ℕ) : ℤ))) = (((3 : ℝ)⁻¹) ^ 14) ^ ℓ := by
    rw [zpow_neg, show 7 * ((2 * ℓ : ℕ) : ℤ) = ((14 * ℓ : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_mul, inv_pow]
  rw [e1, e2]

/-- **Proposition 4.8 for the sign `+`**: `C` depends only on the data, `R`, `λ`, `s₋` and `s₊`, and
for each `K ≥ 4`, eventually along the sequence,
`𝔼[⨍_U |P_{s τ_{n'}} g|²] ≤ C 3^{−K}` for all `s ∈ [s₋, s₊]` and all `g ∈ 𝒜_K`. -/
theorem lldec_plus (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R lam : ℝ) (hlam : 0 ≤ lam) (sminus splus : ℝ) (hs : 0 < sminus ∧ sminus ≤ splus) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) →
    ∀ m n n' : ℕ → ℤ, (∀ N, n N < n' N ∧ n' N < m N - 2) →
      Tendsto (fun N ↦ m N - n' N) atTop atTop →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) →
    ∀ o : ℤ, o = 2 ∨ o = 0 → ∀ K : ℤ, 4 ≤ K → ∀ᶠ N in atTop, ∀ s ∈ Set.Icc sminus splus,
    ∀ g : (ℤ → ShellField d) → Vec d → ℝ, Measurable (Function.uncurry g) → (∀ ω x, |g ω x| ≤ 2) →
      (∀ ω ∈ OmegaReg d (γ N),
        (∀ y ∈ cellIndex d (n N) (m N - o), ∀ x ∈ cube (latticePt (n N) y) (n N),
          ∀ x' ∈ cube (latticePt (n N) y) (n N), g ω x = g ω x') ∧
        ∀ y ∈ cellIndex d (n' N - K) (m N - o),
          ∫ x in cube (latticePt (n' N - K) y) (n' N - K), g ω x = 0) →
      ∫⁻ ω, (volume (cube (0 : Vec d) (m N - o)))⁻¹ * (∫⁻ x in cube (0 : Vec d) (m N - o),
          ENNReal.ofReal (killedIntegral hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω
            (cube (0 : Vec d) (m N - o)) (s * diffusiveTime (M N) (n' N)).toNNReal (g ω) x ^ 2))
        ∂(M N).P.toMeasure ≤ ENNReal.ofReal (Cstar * (3 : ℝ) ^ (-K)) := by
  obtain ⟨ρ₀, χ₀, hρs₀, hρt₀, hρn₀, hρi₀, hχs, h0, hχ0, hχ1, hχmid⟩ := lldec1b_exists_weights
  have h1 (t : ℝ) : |χ₀ t| ≤ 1 := (abs_of_nonneg (hχ0 t)).trans_le (hχ1 t)
  set K₀ : ℝ := (1 + max R 0) * (lam + 1) / Real.log 3 + 1 with hK₀def
  have hlog : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hK₀ : 0 ≤ K₀ := by
    have : 0 ≤ lam + 1 := by linarith
    have : 0 ≤ max R 0 := le_max_right _ _
    positivity
  obtain ⟨δ, Cm, c, γm, J, hδ, hCm, hc, hγm, -, hmid⟩ :=
    lldec2b_mid d hd cstar hcstar K₀ hK₀ χ₀ hχs h0 h1
  obtain ⟨Cg, hCg, hgauss⟩ := lldec3_gauss d hd cstar hcstar sminus splus hs hχs h0 h1
  obtain ⟨Ccell, -, havg⟩ := lldec1a_average d hd
  obtain ⟨Ca, γa, hCa, hγa, -, havg⟩ := havg cstar hcstar
  obtain ⟨Ch, γh, hCh, hγh, -, hhigh⟩ :=
    lldec1b_high d cstar hcstar.1 ρ₀ χ₀ hρs₀ hρt₀ hρn₀ hρi₀ hχs h0 h1
  obtain ⟨_, γt, -, hγt, -, htimes⟩ := lldec1a_times d cstar hcstar.1
  set M₁ : ℝ := max 1 splus with hM₁
  have hM₁1 : (1 : ℝ) ≤ M₁ := le_max_left _ _
  have hM₁0 : 0 < M₁ := one_pos.trans_le hM₁1
  have hπ := Real.pi_pos
  refine ⟨8 * M₁ * Cg / Real.pi + 2 * Cm / Real.pi + 1, by positivity, ?_⟩
  intro γ hγ hγ0 M hM hRot m n n' hn hmn hRat hH o ho K hK
  -- `R₁`, `L = 2ℓ` and `η`
  set T3 : ℝ := (3 : ℝ) ^ (-K) with hT3
  have hT30 : 0 < T3 := zpow_pos three_pos _
  set R₁ : ℝ := M₁ * (3 : ℝ) ^ K with hR₁def
  have hR₁1 : 1 ≤ R₁ :=
    one_le_mul_of_one_le_of_one_le hM₁1 (one_le_zpow₀ (by norm_num) (by omega))
  have hR₁0 : 0 < R₁ := one_pos.trans_le hR₁1
  set α : ℝ := 2 + 8 * R₁ / Real.pi with hα
  have hα0 : 0 ≤ α := by positivity
  set Ch' : ℝ := Ch * (δ ^ 4)⁻¹ with hCh'
  obtain ⟨ℓ, hℓc, hℓs, hℓsum⟩ := lldec_exists_level (Ccell := Ccell) (A := α * Ca)
    (B := 2 / Real.pi * Ch') hs.1 (show 0 < T3 / 4 by positivity)
  set ε : ℝ := T3 / 4 / (8 * R₁ / Real.pi * (1 + R₁) ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨γg, hγg, L₀, hgauss⟩ := hgauss ε hε0
  -- the thresholds along the sequence
  have hγw : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
  have hCa0 : 0 < Ca := one_pos.trans_le hCa
  have herr := ((lldec_tendsto_errors hCa0 hc α (2 / Real.pi * Cm)).comp hγw).eventually_le_const
    (show 0 < T3 / 4 by positivity)
  have hsmall (x : ℝ) (hx : 0 < x) : ∀ᶠ N in atTop, γ N ≤ x := hγ0.eventually_le_const hx
  have hlev : ∀ᶠ N in atTop, γ N * (4 * (ℓ : ℝ) + 2) ≤ 1 := by
    have h := hγ0.mul_const (4 * (ℓ : ℝ) + 2)
    rw [zero_mul] at h
    exact h.eventually_le_const one_pos
  filter_upwards [herr, hlev, hsmall γm hγm, hsmall γa hγa, hsmall γh hγh, hsmall γt hγt,
    hsmall γg hγg, hH.eventually_le_const (lt_add_one lam),
    hmn.eventually_ge_atTop ((J : ℤ) + L₀ + 2)] with N hN hNℓ hNm hNa hNh hNt hNg hNH hNmn
  intro s hsmem g hg hg2 hcells
  simp only [Function.comp_apply] at hN
  have hs0 : 0 < s := hs.1.trans_le hsmem.1
  have hnn := hn N
  set τ : ℤ → ℝ := diffusiveTime (M N) with hτdef
  have hτ (k : ℤ) : 0 < τ k := div_pos (zpow_pos three_pos _) (Annealed.sigmaBar (M N) k).2
  set l : ℤ := m N - o with hl
  set T : ℝ := s * τ (n' N) with hTdef
  have hT : 0 < T := mul_pos hs0 (hτ _)
  have hTR : T ≤ R₁ * τ (n' N) := by
    refine mul_le_mul_of_nonneg_right (hsmem.2.trans ((le_max_right 1 splus).trans ?_)) (hτ _).le
    exact le_mul_of_one_le_right hM₁0.le (one_le_zpow₀ (by norm_num) (by omega))
  set k₀ : ℤ := n N - 2 * ((2 * ℓ : ℕ) : ℤ) with hk₀
  set τs : ℝ := τ (n N - 2 * (ℓ : ℤ)) with hτs
  have hτs0 : 0 < τs := hτ _
  -- `τ_{n−2ℓ} ≤ t_*`
  have hτT : τs ≤ T := by
    have h := (htimes (γ N) (M N) (hM N) hNt (n N - 2 * (ℓ : ℤ)) (n' N) (by omega)).2.1.1
    rw [← hτdef, ← hτs, le_div_iff₀ hτs0] at h
    have h9 : (9 : ℝ) ^ ℓ ≤
        (3 : ℝ) ^ ((7 : ℝ) * ((n' N : ℝ) - ((n N - 2 * (ℓ : ℤ) : ℤ) : ℝ)) / 4) := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (n N : ℝ) ≤ n' N := by exact_mod_cast hnn.1.le
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      push_cast
      linarith
    calc τs = 1 * τs := (one_mul _).symm
      _ ≤ sminus * (1 / 2 * (9 : ℝ) ^ ℓ) * τs :=
          mul_le_mul_of_nonneg_right (by linarith) hτs0.le
      _ = sminus * (1 / 2 * (9 : ℝ) ^ ℓ * τs) := by ring
      _ ≤ s * τ (n' N) := mul_le_mul hsmem.1
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by norm_num))
            hτs0.le).trans h) (by positivity) hs0.le
  -- `γ (l − k₀) ≤ K₀`, from `e.height.id`
  have hK₀N : γ N * ((l : ℝ) - k₀) ≤ K₀ := by
    have hh := (PathMoments.ljmpar_height_consequences (cstar := cstar) (γ := γ N)
      (ν := (M N).nu) (h := 1) (Crow := 0) (R := R) hcstar
      ⟨(hγ N).1, (hγ N).2.trans (by norm_num)⟩ (M N).nu_pos.le (n := n N) (m := m N) (by omega)
      (hRat N) one_pos le_rfl (by norm_num)).2.2.1
    set H := height (M N).nu (γ N) cstar (m N) (n N) with hHdef
    have hR0 : 0 ≤ R := by
      refine le_trans ?_ (hRat N)
      unfold molecularRatio
      have := hcstar.1
      have := (hγ N).1
      positivity
    rw [max_eq_left hR0] at hK₀def
    rw [div_le_iff₀ (by linarith)] at hh
    have hh' : γ N * ((m N : ℝ) - n N - 2) ≤ (1 + R) * (lam + 1) / Real.log 3 := by
      rw [le_div_iff₀ hlog]
      refine hh.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hNH (by linarith)
    have ho0 : (0 : ℝ) ≤ o := by exact_mod_cast (show 0 ≤ o by omega)
    have e : (l : ℝ) - k₀ = ((m N : ℝ) - n N - 2) + (4 * (ℓ : ℝ) + 2 - o) := by
      rw [hl, hk₀]
      push_cast
      ring
    have h2 : γ N * (4 * (ℓ : ℝ) + 2 - o) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sub_le_self _ ho0) (hγ N).1.le).trans hNℓ
    rw [e, mul_add, hK₀def]
    exact add_le_add hh' h2
  -- the weight `ρ` and the function `g`
  obtain ⟨hρ, hρc, hρt, hρn, hρi⟩ := lldec1b_mollifier hρs₀ hρt₀ hρn₀ hρi₀ hτs0
  set ρ : ℝ → ℝ := fun r ↦ τs⁻¹ * ρ₀ (r / τs) with hρdef
  have hρ0t : tsupport ρ ⊆ Set.Ioi 0 := hρt.trans Set.Ioo_subset_Ioi_self
  have hgm (ω : ℤ → ShellField d) : Measurable (g ω) := hg.comp measurable_prodMk_left
  have hgn (ω : ℤ → ShellField d) (x : Vec d) : ‖g ω x‖ ≤ 2 := hg2 ω x
  have hQ : cube (0 : Vec d) l = openCube 0 ((3 : ℝ) ^ l) := ivcell_cube_eq_openCube _ _
  have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hQd := Viscous.viscousCube_domain (0 : Vec d) ((3 : ℝ) ^ l)
  have hQo : IsOpen (cube (0 : Vec d) l) := hQ ▸ hQd.isOpen
  have hQfin : volume (cube (0 : Vec d) l) ≠ ⊤ :=
    hQ ▸ hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  -- the four bounds
  obtain ⟨G, hGm, hGreg, hGc, hG⟩ := hmid (γ N) (hγ N) hNm (M N) (hM N) (hRot N) (m N) l k₀ (n' N)
    (by omega) (by omega) (by omega) hK₀N
  have hGmid := hG g hgm hgn ρ hρ hρc hρ0t hρn hρi T R₁ hT hR₁1 hTR
  have ha := havg (γ N) (hγ N) hNa (M N) (hM N) (hRot N) (m N) (n N) l ℓ (by omega) (by omega) hℓc
    ρ hρn hρi hρt g hgm hgn fun ω hω ↦ (hcells ω hω).1
  have hb (ϑ : ℝ) (hϑ : ϑ ∈ Set.Icc (-R₁) R₁) := hgauss (γ N) (hγ N) hNg (M N) (hM N) (hRot N)
    (m N) (n' N) o K (by omega) ho (by omega) s hsmem g hg hg2 (fun ω hω ↦ (hcells ω hω).2) R₁ ϑ
    (abs_le.2 hϑ)
  have hh (ω : ℤ → ShellField d) := hhigh hd (γ N) (hγ N) (M N) (hM N) hNh
    ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω (cube (0 : Vec d) l) (g ω) hQo hQfin (hgm ω) (hgn ω) (n N)
    (2 * ℓ) T δ (by
      rw [show ((2 * ℓ : ℕ) : ℤ) = 2 * (ℓ : ℤ) by push_cast; ring]
      exact hτT) hδ
  rw [show n N - ((2 * ℓ : ℕ) : ℤ) = n N - 2 * (ℓ : ℤ) by push_cast; ring] at hh
  simp only [← hτdef, ← hτs, ← hk₀] at hh hGmid ha hb
  rw [hQ] at ha hb hh hGmid ⊢
  have key := lldec_average hd (hγ N) (M N) (hM N) hcstar.1 (m N) 0 h3l hg hgn hρ hρc hρ0t hρn
    hρi hχs h0 h1 hχmid hT hR₁0.le (Λ := δ / τ k₀) hGm hGreg
    (p := 4 * Real.exp (-(γ N)⁻¹))
    (a := Ca * (3 : ℝ) ^ (-(ℓ : ℤ)) + 32 * Real.exp (-(Ca * γ N * |Real.log (γ N)| ^ 6)⁻¹))
    (b := Cg * (3 : ℝ) ^ (-(2 * K)) + (1 + R₁) ^ 2 * ε)
    (c := Cm * (R₁⁻¹ + Real.exp (-(c / γ N))))
    (h := Ch' * (3 : ℝ) ^ (-(7 * ((2 * ℓ : ℕ) : ℤ))))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hGc ha hb hGmid fun ω _ ↦ hh ω
  -- the sum of the errors
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hb1 : 8 * R₁ / Real.pi * (Cg * (3 : ℝ) ^ (-(2 * K))) = 8 * M₁ * Cg / Real.pi * T3 := by
    have e : (3 : ℝ) ^ K * (3 : ℝ) ^ (-(2 * K)) = T3 := by
      rw [← zpow_add₀ three_ne_zero, hT3]
      congr 1
      ring
    rw [← e, hR₁def]
    ring
  have hb2 : 8 * R₁ / Real.pi * ((1 + R₁) ^ 2 * ε) = T3 / 4 := by
    rw [hε]
    field_simp
  have hc1 : 2 / Real.pi * (Cm * R₁⁻¹) ≤ 2 * Cm / Real.pi * T3 := by
    have e : R₁⁻¹ ≤ T3 := by
      rw [hR₁def, mul_inv, hT3, zpow_neg]
      exact mul_le_of_le_one_left (inv_nonneg.2 (zpow_nonneg (by norm_num) _))
        (inv_le_one_of_one_le₀ hM₁1)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hCm.le)
      (by positivity)).trans_eq (by ring)
  have e : 4 * (4 * Real.exp (-(γ N)⁻¹)) + (2 + 8 * R₁ / Real.pi) * (Ca * (3 : ℝ) ^ (-(ℓ : ℤ)) +
        32 * Real.exp (-(Ca * γ N * |Real.log (γ N)| ^ 6)⁻¹)) +
      8 * R₁ / Real.pi * (Cg * (3 : ℝ) ^ (-(2 * K)) + (1 + R₁) ^ 2 * ε) +
      2 / Real.pi * (Cm * (R₁⁻¹ + Real.exp (-(c / γ N))) +
        Ch' * (3 : ℝ) ^ (-(7 * ((2 * ℓ : ℕ) : ℤ)))) =
      (16 * Real.exp (-(γ N)⁻¹) + α * (32 * Real.exp (-(Ca * γ N * |Real.log (γ N)| ^ 6)⁻¹)) +
        2 / Real.pi * Cm * Real.exp (-(c / γ N))) +
      (α * Ca * (3 : ℝ) ^ (-(ℓ : ℤ)) +
        2 / Real.pi * Ch' * (3 : ℝ) ^ (-(7 * ((2 * ℓ : ℕ) : ℤ)))) +
      8 * R₁ / Real.pi * (Cg * (3 : ℝ) ^ (-(2 * K))) +
      8 * R₁ / Real.pi * ((1 + R₁) ^ 2 * ε) + 2 / Real.pi * (Cm * R₁⁻¹) := by
    rw [show 2 + 8 * R₁ / Real.pi = α from rfl]
    ring
  have eC : (8 * M₁ * Cg / Real.pi + 2 * Cm / Real.pi + 1) * T3 =
      8 * M₁ * Cg / Real.pi * T3 + 2 * Cm / Real.pi * T3 + T3 := by ring
  rw [e, hb1, hb2, eC]
  linarith

end LagrangianIntermittency.Decay
