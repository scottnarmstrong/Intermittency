module

public import IntermittentField.Second.Rate.Main
import IntermittentField.Second.Rate.Field
import IntermittentField.Second.Pathwise.Dual
import IntermittentField.Second.Dirichlet.Linear
import MatrixChaos.Common.Sobolev.Basic.Dual
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le

/-!
# The limit of the second variation (`tendsto_secondVariation`)

`sections/10-second.tex:55-56` (Step 4). `t₀t₁/γ_N → c₀²` (`sorate_scale_limit`, from
(e.model.profile)/(e.model.sigma), `abs_sigmaBar_sub_profile_le`); `‖A₀₁e‖_{L²(D)} ≤ 2M₀M₁`
(`sorate_A_le`) has moments bounded uniformly in `N` (`sorate_shell_moment`); the rate of Step 3
(`sorate_rate`) and `sofrac_le_L2` give the limit. The fixed law of `𝐣₀` is not used.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `t_{m_N-k₀} t_{m_N-k₁} / γ_N → c₀²`. -/
private theorem sorate_scale_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (M N))
    (m : ℕ → ℤ) (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (M N).nu (γ N) cstar (m N)) atTop (𝓝 ρ₀)) :
    Tendsto (fun N ↦ (γ N)⁻¹ *
        ((3 : ℝ) ^ (γ N * ((m N : ℝ) - k₀)) / sigmaBar (M N) (m N) *
          ((3 : ℝ) ^ (γ N * ((m N : ℝ) - k₁)) / sigmaBar (M N) (m N))))
      atTop (𝓝 (((cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))) ^ 2)) := by
  set σ : ℕ → ℝ := fun N ↦ sigmaBar (M N) (m N) with hσdef
  set S : ℕ → ℝ := fun N ↦ profile (M N).nu (γ N) cstar (m N) with hSdef
  have hσ : ∀ N, 0 < σ N := fun N ↦ (Annealed.sigmaBar (M N) (m N)).2
  have h3 : ∀ x : ℝ, 0 < (3 : ℝ) ^ x := fun x ↦ Real.rpow_pos_of_pos (by norm_num) x
  have hc := hcstar.1
  -- `S/σ̄ → 1`
  have hR : Tendsto (fun N ↦ S N / σ N) atTop (𝓝 1) := by
    obtain ⟨γ₁, C, hγ₁, H⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
    have hw : Tendsto γ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩
    have hl := (((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp hw).abs.const_mul C)
    rw [abs_zero, mul_zero] at hl
    have h0 : Tendsto (fun N ↦ S N / σ N - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hl
      filter_upwards [hγ0.eventually (eventually_le_nhds hγ₁)] with N hN
      have h := H (γ N) (hγ N) hN (M N) (hM N) (hRot N) (m N)
      change |σ N - S N| ≤ C * Real.sqrt (γ N) * |Real.log (γ N)| * σ N at h
      rw [Real.norm_eq_abs, div_sub_one (hσ N).ne', abs_div, abs_of_pos (hσ N), abs_sub_comm,
        div_le_iff₀ (hσ N)]
      refine h.trans (le_of_eq ?_)
      simp only [Function.comp_apply, abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    simpa using h0.add_const 1
  have hpow : ∀ a : ℝ, Tendsto (fun N ↦ (3 : ℝ) ^ (-(γ N * a))) atTop (𝓝 1) := fun a ↦ by
    have h := (hγ0.mul_const a).neg
    rw [zero_mul, neg_zero] at h
    have h' := (Real.continuousAt_const_rpow (a := 3) (b := 0) (by norm_num)).tendsto.comp h
    rwa [Real.rpow_zero] at h'
  have hlim := ((hR.pow 2).mul (hpow (k₀ + k₁))).mul
    (((hϱ.const_add 1).const_mul cstar).inv₀ (by positivity))
  have hval : (1 : ℝ) ^ 2 * 1 * (cstar * (1 + ρ₀))⁻¹ =
      ((cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have h0 : 0 ≤ cstar * (1 + ρ₀) := by positivity
    rw [← Real.rpow_natCast ((cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul h0]
    norm_num [Real.rpow_neg_one]
  rw [hval] at hlim
  refine hlim.congr fun N ↦ ?_
  have hγN := hγ N
  have hu := h3 (γ N * (m N : ℝ))
  -- `S² γ = c* 3^{2γm} (1+ϱ)`
  have h2 : (3 : ℝ) ^ (2 * γ N * (m N : ℝ)) = ((3 : ℝ) ^ (γ N * (m N : ℝ))) ^ 2 := by
    rw [sq, ← Real.rpow_add (by norm_num)]; ring_nf
  have hS : S N ^ 2 = (M N).nu ^ 2 + cstar * (γ N)⁻¹ * ((3 : ℝ) ^ (γ N * (m N : ℝ))) ^ 2 := by
    rw [← h2]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hc.le (inv_nonneg.2 hγN.le)) (h3 _).le))
  have hϱN : molecularRatio (M N).nu (γ N) cstar (m N) =
      (M N).nu ^ 2 * γ N / (cstar * ((3 : ℝ) ^ (γ N * (m N : ℝ))) ^ 2) := by
    rw [← h2]; rfl
  have hsplit : ∀ k : ℕ, (3 : ℝ) ^ (γ N * ((m N : ℝ) - k)) =
      (3 : ℝ) ^ (γ N * (m N : ℝ)) * (3 : ℝ) ^ (-(γ N * k)) := fun k ↦ by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hsum : (3 : ℝ) ^ (-(γ N * ((k₀ : ℝ) + k₁))) =
      (3 : ℝ) ^ (-(γ N * k₀)) * (3 : ℝ) ^ (-(γ N * k₁)) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hσN := hσ N
  have hden : cstar * (1 + molecularRatio (M N).nu (γ N) cstar (m N)) =
      γ N * S N ^ 2 / ((3 : ℝ) ^ (γ N * (m N : ℝ))) ^ 2 := by
    rw [hS, hϱN]; field_simp; ring
  have hS0 : 0 < S N := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos hc (inv_pos.2 hγN)) (h3 _)))
  change _ = (γ N)⁻¹ * ((3 : ℝ) ^ (γ N * ((m N : ℝ) - k₀)) / σ N *
    ((3 : ℝ) ^ (γ N * ((m N : ℝ) - k₁)) / σ N))
  rw [hden, hsum, hsplit k₀, hsplit k₁]
  field_simp

/-- The negative norm of a multiple. -/
private theorem sorate_negNorm_const_mul (s c : ℝ) (L : (Fin d → Fin d →
    TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) :
    MatrixChaos.sobolevNegNorm s (fun Φ ↦ c * L Φ) =
      ENNReal.ofReal |c| * MatrixChaos.sobolevNegNorm s L := by
  simp only [MatrixChaos.sobolevNegNorm, enorm_mul, ENNReal.mul_iSup, Real.enorm_eq_ofReal_abs]

private theorem sorate_functional_smul (c : ℝ) (f : Vec d → Vec d) (e : Vec d) :
    sopathFunctional (fun y ↦ c • f y) e = fun Φ ↦ c * sopathFunctional f e Φ := by
  funext Φ
  simp only [sopathFunctional]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [hx, smul_dotProduct]

/-- `‖a f + b g‖_{H^{-1/4}} ≤ |a| ‖f‖_{H^{-1/4}} + |b| R` when `‖g‖_{L²(D)} ≤ R`. -/
private theorem sorate_negNorm_split {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) 0))) {e : Vec d} (he : e ⬝ᵥ e = 1)
    (a b : ℝ) {R : ℝ} (hR : Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (g x)) ≤ R) :
    MatrixChaos.sobolevNegNorm (1 / 4) (sopathFunctional (fun y ↦ a • f y + b • g y) e) ≤
      ENNReal.ofReal |a| * MatrixChaos.sobolevNegNorm (1 / 4) (sopathFunctional f e) +
        ENNReal.ofReal |b| * ENNReal.ofReal R := by
  have hfa : MemLp (fun y ↦ a • f y) 2 (volume.restrict (cube (0 : Vec d) 0)) := hf.const_smul a
  have hgb : MemLp (fun y ↦ b • g y) 2 (volume.restrict (cube (0 : Vec d) 0)) := hg.const_smul b
  rw [sopath_functional_add hfa hgb, sorate_functional_smul, sorate_functional_smul]
  refine (MatrixChaos.sobolevNegNorm_add_le _ _ _).trans ?_
  rw [sorate_negNorm_const_mul, sorate_negNorm_const_mul]
  exact add_le_add le_rfl (mul_le_mul' le_rfl
    ((sopath_negNorm_le hg he).trans (ENNReal.ofReal_le_ofReal hR)))

/-- **The limit of the second variation** (`10:20`), without the fixed law of `𝐣₀`. -/
theorem sorate_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (M N).nu (γ N) cstar (m N)) atTop (𝓝 ρ₀))
    (e : Vec d) (he : e ⬝ᵥ e = 1) (q : ℝ) (hq : 2 ≤ q) :
    haveI : NeZero d := ⟨by omega⟩
    let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellResponseGrad (fun x ↦ J N k ω x *ᵥ e)
    let A : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      shellResponseGrad (fun x ↦ J N k₀ ω x *ᵥ V N k₁ ω x + J N k₁ ω x *ᵥ V N k₀ ω x)
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    Tendsto (fun N ↦ ∫⁻ ω, MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
        (cube (0 : Vec d) 0).indicator
          (fun y ↦ (γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ k₁ ω y *ᵥ e) -
            c₀ ^ 2 • A N ω y)
          (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e)) ^ q ∂(M N).P.toMeasure)
      atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  intro J V A c₀
  have hq0 : 0 < q := by linarith
  obtain ⟨C, γ₁, hγ₁, HR⟩ := sorate_rate d hd cstar hcstar (k₁ + 1) q hq
  obtain ⟨Csh, Hsh⟩ := sorate_shell_moment d (k₁ + 1)
  set t : ℕ → ℕ → ℝ := fun N k ↦ (3 : ℝ) ^ (γ N * ((m N : ℝ) - k)) / sigmaBar (M N) (m N) with ht
  set b : ℕ → ℝ := fun N ↦ (γ N)⁻¹ * (t N k₀ * t N k₁) - c₀ ^ 2 with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have := (sorate_scale_limit d hd cstar hcstar k₀ k₁ γ hγ hγ0 M hM hRot m ρ₀ hρ₀ hϱ).sub_const
      (c₀ ^ 2)
    rwa [sub_self] at this
  set B : ℝ := |Csh| * Real.sqrt (3 * q) with hB
  have hB0 : 0 ≤ B := by positivity
  set R : ℕ → ℝ≥0∞ := fun N ↦ 2 ^ (q - 1) *
    (ENNReal.ofReal (C * γ N ^ (1 / 2 : ℝ)) ^ q +
      (ENNReal.ofReal |b N| * ENNReal.ofReal (2 * (B * B))) ^ q) with hR
  have hR0 : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ C * γ N ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := (hγ0.rpow_const (p := 1 / 2) (Or.inr (by norm_num))).const_mul C
      rwa [Real.zero_rpow (by norm_num), mul_zero] at this
    have h2 := (ENNReal.tendsto_ofReal h1).ennrpow_const q
    have h3 := (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hb.abs)
      (Or.inr (ENNReal.ofReal_ne_top (r := 2 * (B * B))))).ennrpow_const q
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0] at h2
    rw [abs_zero, ENNReal.ofReal_zero, zero_mul, ENNReal.zero_rpow_of_pos hq0] at h3
    have h4 := ENNReal.Tendsto.const_mul (a := 2 ^ (q - 1)) (h2.add h3)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top))
    rwa [add_zero, mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR0
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hγ0.eventually (eventually_le_nhds hγ₁)] with N hN
  set P := (M N).P.toMeasure with hP
  have hγN := hγ N
  -- the shell sizes
  set Mk : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    (Root.shellSize (γ N) (m N - k) (cube (0 : Vec d) (m N)) (ω (m N - k))).toReal with hMk
  have hMkm : ∀ k, Measurable (Mk k) := fun k ↦
    ((Root.measurable_shellSize (γ N) (m N - k) (cube (0 : Vec d) (m N))).comp
      (measurable_pi_apply (m N - (k : ℤ)))).ennreal_toReal
  have hMk0 : ∀ k ω, 0 ≤ Mk k ω := fun k ω ↦ ENNReal.toReal_nonneg
  have hMkmom : ∀ k, k ≤ k₁ + 1 → eLpNorm (Mk k) (ENNReal.ofReal (3 * q)) P ≤ ENNReal.ofReal B := by
    intro k hkK
    have h := Hsh (M N) (m N) k hkK (3 * q) (by linarith)
    rw [(hM N).1] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)))
  set Y : (ℤ → ShellField d) → ℝ := fun ω ↦ 2 * (Mk k₀ ω * Mk k₁ ω) with hY
  have hYm : Measurable Y := ((hMkm k₀).mul (hMkm k₁)).const_mul _
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω ↦
    mul_nonneg zero_le_two (mul_nonneg (hMk0 _ ω) (hMk0 _ ω))
  have hYmom : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ q ∂P ≤ ENNReal.ofReal (2 * (B * B)) ^ q := by
    have h1 : eLpNorm (fun ω ↦ Mk k₀ ω * Mk k₁ ω) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (B * B) := by
      have h := sorate_holder3 (μ := P) (Z := fun _ ↦ (1 : ℝ)) (hMkm k₀) (hMkm k₁) measurable_const
        (hMk0 k₀) (hMk0 k₁) (fun _ ↦ zero_le_one) hq0
      simp only [mul_one] at h
      have h1 : eLpNorm (fun _ : ℤ → ShellField d ↦ (1 : ℝ)) (ENNReal.ofReal (3 * q)) P = 1 := by
        rw [eLpNorm_const _ (by simpa using (by positivity : 0 < 3 * q))
          (IsProbabilityMeasure.ne_zero P)]
        simp
      rw [h1, mul_one] at h
      rw [ENNReal.ofReal_mul hB0]
      exact h.trans (mul_le_mul' (hMkmom k₀ (by omega)) (hMkmom k₁ (by omega)))
    have h2 : eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal (2 * (B * B)) := by
      have h3 : Y = (2 : ℝ) • fun ω ↦ Mk k₀ ω * Mk k₁ ω := rfl
      rw [h3, eLpNorm_const_smul, Real.enorm_eq_ofReal zero_le_two, ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul' le_rfl h1
    rw [sorate_eLpNorm_eq hYm hY0 hq0] at h2
    have h4 := ENNReal.rpow_le_rpow h2 hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h4
  -- the rate of Step 3
  have hrate := HR k₀ k₁ hk (Nat.lt_succ_self k₁) (γ N) hγN hN (M N) (hM N) (hRot N) (m N) e he
  set g : (ℤ → ShellField d) → Vec d → Vec d := fun ω y ↦
    secondVariation (M N).nu_pos (m N) k₀ k₁ ω y *ᵥ e - (t N k₀ * t N k₁) • A N ω y with hg
  set X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    MatrixChaos.sobolevNegNorm (1 / 4) (sopathFunctional (g ω) e) with hX
  have hXmom : ∫⁻ ω, X ω ^ q ∂P ≤ ENNReal.ofReal (C * γ N ^ (3 / 2 : ℝ)) ^ q := by
    change (∫⁻ ω, X ω ^ q ∂P) ^ (1 / q) ≤ ENNReal.ofReal (C * γ N ^ (3 / 2 : ℝ)) at hrate
    have h := ENNReal.rpow_le_rpow hrate hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h
  have hpt : ∀ ω, MatrixChaos.sobolevNegNorm (1 / 4) (sopathFunctional
      (fun y ↦ (γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ k₁ ω y *ᵥ e) - c₀ ^ 2 • A N ω y) e) ≤
      ENNReal.ofReal (γ N)⁻¹ * X ω + ENNReal.ofReal |b N| * ENNReal.ofReal (Y ω) := fun ω ↦ by
    have hAm : MemLp (A N ω) 2 (volume.restrict (cube (0 : Vec d) 0)) := sodir_memLp_grad _
    have hgm : MemLp (g ω) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      (sorate_memLp_sv (M N).nu_pos (m N) k₀ k₁ ω e).sub (hAm.const_smul (t N k₀ * t N k₁))
    have hsplit : (fun y ↦ (γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ k₁ ω y *ᵥ e) -
        c₀ ^ 2 • A N ω y) = fun y ↦ (γ N)⁻¹ • g ω y + b N • A N ω y := by
      funext y
      simp only [hg, hbdef]
      module
    rw [hsplit]
    have h := sorate_negNorm_split hgm hAm he (γ N)⁻¹ (b N)
      (sorate_A_le (γ N) (m N) k₀ k₁ ω he)
    rwa [abs_of_pos (inv_pos.2 hγN)] at h
  change ∫⁻ ω, MatrixChaos.sobolevNegNorm (1 / 4) (sopathFunctional
      (fun y ↦ (γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ k₁ ω y *ᵥ e) - c₀ ^ 2 • A N ω y)
        e) ^ q ∂P ≤ R N
  have hYm' : Measurable fun ω ↦ (ENNReal.ofReal |b N| * ENNReal.ofReal (Y ω)) ^ q :=
    (measurable_const.mul hYm.ennreal_ofReal).pow_const q
  refine (lintegral_mono (g := fun ω ↦ 2 ^ (q - 1) * ((ENNReal.ofReal (γ N)⁻¹ * X ω) ^ q +
    (ENNReal.ofReal |b N| * ENNReal.ofReal (Y ω)) ^ q)) fun ω ↦
      (ENNReal.rpow_le_rpow (hpt ω) hq0.le).trans
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
    lintegral_add_right _ hYm']
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
    refine (mul_le_mul' le_rfl hXmom).trans (le_of_eq ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hγN.le)]
    have h : γ N ^ (3 / 2 : ℝ) = γ N * γ N ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hγN, Real.rpow_one]
    rw [h]
    congr 2
    field_simp
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
    exact mul_le_mul' le_rfl hYmom

end

end IntermittentField
