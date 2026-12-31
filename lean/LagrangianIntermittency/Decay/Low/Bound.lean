module

public import LagrangianIntermittency.Decay.Low.Frequencies
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import LagrangianIntermittency.ABK5.Package.Carrier
import LagrangianIntermittency.ABK5.QTail.Tail
import LagrangianIntermittency.Decay.Low.Pointwise
import LagrangianIntermittency.Decay.Semigroup.Times
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Invariance.Event.Defs
import LagrangianIntermittency.Invariance.Parameters.Asymptotics
import LagrangianIntermittency.Invariance.Parameters.Bounds
import LagrangianIntermittency.Invariance.Parameters.Ratio
import LagrangianIntermittency.Invariance.Resolvent.Compare
import LagrangianIntermittency.Peclet.Upper.Cover
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Exponents.Dimension.Cells
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-!
# The low frequencies in mean square (Proposition 4.8, Step 5, `e.decay.gauss`)

`sections/12-decay.tex:69-80`. `𝔼 ‖I_ϑ‖²_U ≤ |U| (C 3^{−2K} + (1 + R₁)² η)` for `|ϑ| ≤ R₁`, where `η
→ 0` as `γ → 0` and `m − n' → ∞` (`lldec3_gauss`). Here `g` is bounded by `2` and has mean zero on
the cells of side `3^{n'−K}` of `U = □_{m−o}` for `ω ∈ Ω_♮`.

The cubes `z + □_{M'−1}`, `M' = n' + K'`, tile `U`; on the good event of `U_z = z + □_{M'}`
(`ω ∈ Ω_♮`, ABK's `Q`, `Ξ ≤ 3` and the exit bound) `lldec3_pointwise` applies, with the resolvent
comparison `llres_compare` on `U_z`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- The probability that ABK's event `Q` fails, for a sample in the carrier `ℤ → ShellField d`. -/
private theorem lldec3_prob_qSet (M : ABKModel d) (Creg CA : ℝ) (l : ℤ) (y : Vec d) (ε : ℝ)
    {b : ℝ≥0∞} (h : (Cutoff.cutoffSampleLaw M).toMeasure (qEvent M Creg CA l y ε)ᶜ ≤ b) :
    M.P.toMeasure (Invariance.llclt1_qSet M Creg CA l y ε)ᶜ ≤ b := by
  have e : M.P.toMeasure (Invariance.llclt1_qSet M Creg CA l y ε)ᶜ =
      (Cutoff.cutoffSampleLaw M).toMeasure
        (Subtype.val ⁻¹' (Invariance.llclt1_qSet M Creg CA l y ε)ᶜ) := by
    rw [← Cutoff.map_cutoffSampleLaw_val M]
    exact (MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)).map_apply _ _
  have hsub : Subtype.val ⁻¹' (Invariance.llclt1_qSet M Creg CA l y ε)ᶜ ⊆
      (qEvent M Creg CA l y ε)ᶜ := fun ω hω hmem ↦ hω ⟨ω.2, hmem⟩
  rw [e]
  exact (measure_mono hsub).trans h

/-- The cells of side `3^{M'−1}` whose cube `z + □_{M'}` leaves `□_k` have relative volume at most
`2 d 3^{M'−k}`. -/
private theorem lldec3_collar {M' k : ℤ} (hM : M' ≤ k)
    [Fintype (cellIndex d (M' - 1) k)] (S : Finset (cellIndex d (M' - 1) k))
    (hS : ∀ y ∈ S, ¬ cube (latticePt (M' - 1) y.1) M' ⊆ cube (0 : Vec d) k) :
    ∑ y ∈ S, volume (cube (latticePt (M' - 1) y.1) (M' - 1)) ≤
      ENNReal.ofReal (2 * d * (3 : ℝ) ^ (M' - k)) * volume (cube (0 : Vec d) k) := by
  have hball (c : Vec d) (l : ℤ) : cube c l = Metric.ball c ((3 : ℝ) ^ l / 2) :=
    IntermittentField.Dimension.cube_eq_ball c l
  have h3k : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
  have h3M : (0 : ℝ) < 3 ^ M' := zpow_pos (by norm_num) _
  set q : ℝ := (3 : ℝ) ^ (M' - k) with hq
  have hq0 : 0 < q := zpow_pos (by norm_num) _
  have hqk : (3 : ℝ) ^ M' = 3 ^ k * q := by
    rw [hq, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; congr 1; ring
  by_cases hq2 : 1 ≤ 2 * (d : ℝ) * q
  · have hsub : ∑ y ∈ S, volume (cube (latticePt (M' - 1) y.1) (M' - 1)) ≤
        volume (cube (0 : Vec d) k) := by
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans_eq ?_
      rw [lipeu_volume_cube_eq (show M' - 1 ≤ k by omega) (0 : Vec d), Finset.sum_congr rfl
        fun (y : cellIndex d (M' - 1) k) _ ↦
          lipeu_volume_cube (latticePt (M' - 1) y.1) (0 : Vec d) (M' - 1),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine hsub.trans (le_mul_of_one_le_left' ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq2
  rw [not_le] at hq2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun y hy ↦ hS y hy fun w _ ↦ ?_
      rw [hball, Metric.mem_ball, Subsingleton.elim w 0, dist_self]
      positivity
    rw [this, Finset.sum_empty]; exact zero_le
  have : NeZero d := ⟨hd.ne'⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2q : 2 * q < 1 := lt_of_le_of_lt (by nlinarith) hq2
  set ρ : ℝ := (3 : ℝ) ^ k / 2 - 3 ^ M' with hρ
  have hρ0 : 0 < ρ := by rw [hρ, hqk]; nlinarith
  have hcells : ∑ y ∈ S, volume (cube (latticePt (M' - 1) y.1) (M' - 1)) =
      volume (⋃ y ∈ S, cube (latticePt (M' - 1) y.1) (M' - 1)) := by
    obtain ⟨hdisj, -, -⟩ := cube_cellPartition (show M' - 1 ≤ k by omega) (0 : Vec d)
    have hcell (y : Fin d → ℤ) :
        (0 : Vec d) + (3 : ℝ) ^ (M' - 1) • (fun i ↦ (y i : ℝ)) = latticePt (M' - 1) y := by
      rw [zero_add, latticePt]
    simp only [hcell] at hdisj
    refine (measure_biUnion_finset (fun y _ z _ hyz ↦ ?_) fun y _ ↦ ?_).symm
    · exact hdisj y.2 z.2 fun h ↦ hyz (Subtype.ext h)
    · rw [hball]; exact measurableSet_ball
  have hsubset : (⋃ y ∈ S, cube (latticePt (M' - 1) y.1) (M' - 1)) ⊆
      cube (0 : Vec d) k \ Metric.ball 0 ρ := by
    refine Set.iUnion₂_subset fun y hy x hx ↦ ?_
    have hk : M' - 1 ≤ k := by omega
    obtain ⟨-, hsub, -⟩ := cube_cellPartition hk (0 : Vec d)
    have hxU : x ∈ cube (0 : Vec d) k := by
      refine hsub y.1 y.2 ?_
      rwa [zero_add]
    refine ⟨hxU, fun hxρ ↦ ?_⟩
    obtain ⟨w, hw, hwU⟩ := Set.not_subset.1 (hS y hy)
    rw [hball, mem_ball_iff_norm] at hw
    rw [hball, mem_ball_zero_iff, not_lt] at hwU
    rw [hball, mem_ball_iff_norm] at hx
    rw [mem_ball_zero_iff] at hxρ
    set c := latticePt (M' - 1) y.1
    have h13 : (3 : ℝ) ^ M' = 3 * 3 ^ (M' - 1) := by
      rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
    have h1 := norm_le_norm_add_norm_sub' w c
    have h2 := norm_le_norm_add_norm_sub' c x
    rw [norm_sub_rev c x] at h2
    have h3 : (0 : ℝ) < 3 ^ (M' - 1) := zpow_pos (by norm_num) _
    rw [hρ] at hxρ
    linarith
  rw [hcells]
  refine (measure_mono hsubset).trans ?_
  have hsubU : Metric.ball (0 : Vec d) ρ ⊆ cube (0 : Vec d) k := by
    rw [hball]; exact Metric.ball_subset_ball (by rw [hρ]; linarith)
  have hvU : volume (cube (0 : Vec d) k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [hball, Real.volume_pi_ball _ (by positivity), Fintype.card_fin,
      mul_div_cancel₀ _ two_ne_zero]
  have hvB : volume (Metric.ball (0 : Vec d) ρ) =
      ENNReal.ofReal (((3 : ℝ) ^ k * (1 - 2 * q)) ^ d) := by
    rw [Real.volume_pi_ball _ hρ0, Fintype.card_fin, hρ, hqk]
    congr 2; ring
  rw [measure_sdiff hsubU measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, hvU, hvB,
    ← ENNReal.ofReal_sub _ (by have := sub_pos.2 h2q; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbern := one_add_mul_le_pow (a := -(2 * q)) (by linarith) d
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hbern
  rw [mul_pow]
  nlinarith [pow_pos h3k d]

/-- **`e.decay.gauss`** (12:70-80). There is `C` (depending on `d`, `c*`, `s₋`, `s₊` and `χ₀`) such
that for every `ε > 0`, once `γ ≤ γ₀` and `m − n' ≥ L₀`: for `U = □_{m−o}`, `o ∈ {0, 2}`, `K ≥ 0`,
`s ∈ [s₋, s₊]`, every jointly measurable `g` with `|g| ≤ 2` which for `ω ∈ Ω_♮` has mean zero on the
cells of side `3^{n'−K}` of `U`, and every `|ϑ| ≤ R₁`, `𝔼 ∫_U |I_ϑ|² ≤ |U| (C 3^{−2K} + (1 + R₁)²
ε)`, where `I_ϑ` is `lldec3_I` with `T = s τ_{n'}`. -/
theorem lldec3_gauss (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (sminus splus : ℝ) (hs : 0 < sminus ∧ sminus ≤ splus) {χ₀ : ℝ → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ₀) (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8))
    (h1 : ∀ t, |χ₀ t| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ L₀ : ℕ,
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m n' o K : ℤ, n' + L₀ ≤ m → (o = 2 ∨ o = 0) → 0 ≤ K →
    ∀ s ∈ Set.Icc sminus splus, ∀ g : (ℤ → ShellField d) → Vec d → ℝ,
      Measurable (Function.uncurry g) → (∀ ω x, |g ω x| ≤ 2) →
      (∀ ω ∈ OmegaReg d γ, ∀ y ∈ cellIndex d (n' - K) (m - o),
        ∫ x in cube (latticePt (n' - K) y) (n' - K), g ω x = 0) →
    ∀ R₁ ϑ : ℝ, |ϑ| ≤ R₁ →
      ∫⁻ ω, (∫⁻ x in cube (0 : Vec d) (m - o), ENNReal.ofReal
          (‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube (0 : Vec d) (m - o)) χ₀
            (s * diffusiveTime M n') (g ω) ϑ x‖ ^ 2)) ∂M.P.toMeasure ≤
        volume (cube (0 : Vec d) (m - o)) *
          ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * K)) + (1 + R₁) ^ 2 * ε) := by
  have : NeZero d := ⟨by omega⟩
  have hs0 := hs.1
  have hsp : 0 < splus := hs.1.trans_le hs.2
  obtain ⟨Cex, cex, hCex, hcex, -, hexit⟩ := LagrangianIntermittency.exit_estimate d hd
  obtain ⟨Cx, ε₀, γX, CregX, CAX, hCx, -, -, hγX, -, hE⟩ := hexit cstar hcstar
  obtain ⟨gQ, Creg0, hgQ, hCreg0, hQ⟩ := llqtail_package d hd cstar hcstar.1
  obtain ⟨γr, CA, Cr, hγr, -, hCA, hCr, hres⟩ :=
    Invariance.Resolvent.llres_compare d hd cstar hcstar.1 Creg0 hCreg0
  obtain ⟨Cfl, cQ, hCfl, hcQ, hQ'⟩ := hQ Creg0 le_rfl CA hCA
  obtain ⟨_, γt, -, hγt, -, htimes⟩ := lldec1a_times d cstar hcstar.1
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L χ₀ := by
    refine ContDiff.lipschitzWith_of_hasCompactSupport ?_ hχs (by simp)
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h0
  set k₀ : ℕ := Invariance.ltpar_k0 splus with hk₀
  have hk4 : 4 * splus ≤ (3 : ℝ) ^ ((7 : ℝ) * k₀ / 4) := (Invariance.ltpar_k0_spec hsp).1
  set D : ℝ := 8 * L + 9 with hD
  have hD0 : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num) L.2) (by norm_num)
  set A : ℝ := 2 ^ (d + 3) * d / Real.sqrt sminus with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * A ^ 2, by positivity, fun ε hε ↦ ?_⟩
  -- the error terms
  set Nf : ℝ → ℕ := fun γ ↦ ⌊γ ^ (-(1 / 12 : ℝ))⌋₊ with hNf
  set a : ℝ → ℝ := fun γ ↦ 12 / Nf γ + 576 * Cr / sminus * γ ^ (1 / 12 : ℝ) +
    2 * D / Real.sqrt (Nf γ) with ha
  set b : ℤ → ℝ := fun J ↦ 2 * Real.exp (-(cex * (9 : ℝ) ^ (J - k₀))) +
    8 * d * Real.exp (-((3 : ℝ) ^ J / (144 * splus))) with hb
  set q : ℝ → ℝ := fun γ ↦ Real.exp (-(cQ * (γ ^ (1 / 3 : ℝ) * |Real.log γ| ^ (6 : ℝ))⁻¹)) with hq
  set e : ℝ → ℝ := fun γ ↦ Real.exp (-(3 / Cx * (γ ^ (1 : ℝ) * |Real.log γ| ^ (6 : ℝ))⁻¹)) with he
  set F : ℝ × ℤ → ℝ := fun p ↦ 2 * (a p.1 + b p.2) ^ 2 + 4 * (2 * q p.1 + 2 * e p.1) +
    8 * d * ((3 : ℝ) ^ p.2)⁻¹ with hF
  have hlog : Tendsto (fun γ : ℝ ↦ |Real.logb 3 γ|) (𝓝[>] 0) atTop := by
    have h := (Real.tendsto_log_nhdsGT_zero.atBot_div_const (Real.log_pos (by norm_num :
      (1 : ℝ) < 3)))
    exact tendsto_abs_atBot_atTop.comp h
  have hinv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Tendsto (fun γ : ℝ ↦ (γ ^ a * |Real.log γ| ^ b)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨Invariance.ltpar_tendsto_rpow_mul_log ha hb, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
    exact mul_pos (Real.rpow_pos_of_pos hγ.1 _)
      (Real.rpow_pos_of_pos (abs_pos.2 (Real.log_neg hγ.1 hγ.2).ne) _)
  have hexp {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Tendsto f (𝓝[>] 0) atTop) :
      Tendsto (fun γ ↦ Real.exp (-(c * f γ))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hf.const_mul_atTop hc)
  have hqt : Tendsto q (𝓝[>] 0) (𝓝 0) := hexp hcQ (hinv (by norm_num) (by norm_num))
  have het : Tendsto e (𝓝[>] 0) (𝓝 0) :=
    hexp (div_pos (by norm_num) (one_pos.trans_le hCx)) (hinv one_pos (by norm_num))
  have hNt : Tendsto (fun γ ↦ (Nf γ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (Invariance.ltpar_tendsto_rpow_neg (by norm_num)))
  have hat : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h := ((hNt.const_div_atTop 12).add
      ((Invariance.ltpar_tendsto_rpow_zero (a := 1 / 12) (by norm_num)).const_mul
        (576 * Cr / sminus))).add ((Real.tendsto_sqrt_atTop.comp hNt).const_div_atTop (2 * D))
    rw [mul_zero, add_zero, add_zero] at h
    exact h
  have hzp {r : ℝ} (hr : 1 < r) : Tendsto (fun J : ℤ ↦ r ^ J) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (zpow_right_strictMono₀ hr).monotone fun y ↦ ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt y hr
    exact ⟨n, by rw [zpow_natCast]; exact hn.le⟩
  have h9 : Tendsto (fun J : ℤ ↦ (9 : ℝ) ^ (J - k₀)) atTop atTop :=
    (hzp (by norm_num : (1 : ℝ) < 9)).comp
      (tendsto_atTop_add_const_right atTop (-(k₀ : ℤ)) tendsto_id)
  have h3 : Tendsto (fun J : ℤ ↦ (3 : ℝ) ^ J) atTop atTop := hzp (by norm_num)
  have hbt : Tendsto b atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (h9.const_mul_atTop hcex)).const_mul
      2).add ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (h3.atTop_div_const (show (0 : ℝ) < 144 * splus by positivity))).const_mul (8 * (d : ℝ)))
    simpa [Function.comp_def, hb] using h
  have hFt : Tendsto F ((𝓝[>] 0) ×ˢ atTop) (𝓝 0) := by
    have h := ((((hat.comp tendsto_fst).add (hbt.comp tendsto_snd)).pow 2).const_mul 2).add
      ((((hqt.comp tendsto_fst).const_mul 2).add ((het.comp tendsto_fst).const_mul 2)).const_mul 4)
      |>.add ((h3.inv_tendsto_atTop.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))).const_mul (8 * (d : ℝ)))
    simpa [Function.comp_def, hF] using h
  obtain ⟨pa, hpa, pb, hpb, hFle⟩ := eventually_prod_iff.1 (hFt.eventually_le_const hε)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hpb
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (3 * Cex) (by norm_num : (1 : ℝ) < 9)
  set J₁ : ℤ := max J₀ (k₀ + j) with hJ₁
  have hγev : ∀ᶠ γ : ℝ in 𝓝[>] 0, pa γ ∧ γ ≤ γX ∧ γ ≤ gQ ∧ γ ≤ γr ∧ γ ≤ γt ∧
      Cfl * (γ ^ (1 / 6 : ℝ) * |Real.log γ| ^ (7 / 2 : ℝ)) ≤ 1 ∧ γ ^ (1 / 3 : ℝ) ≤ 1 / 4 ∧
      (J₁ : ℝ) ≤ |Real.logb 3 γ| / 24 := by
    have hle {c : ℝ} (hc : 0 < c) : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ≤ c :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hc) fun γ h ↦ h.2.le
    have h6 : ∀ᶠ γ : ℝ in 𝓝[>] 0,
        Cfl * (γ ^ (1 / 6 : ℝ) * |Real.log γ| ^ (7 / 2 : ℝ)) ≤ 1 := by
      have h := (Invariance.ltpar_tendsto_rpow_mul_log (a := 1 / 6) (b := 7 / 2) (by norm_num)
        (by norm_num)).const_mul Cfl
      rw [mul_zero] at h
      exact h.eventually_le_const one_pos
    have h13 := (Invariance.ltpar_tendsto_rpow_zero (a := 1 / 3) (by norm_num)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 4)
    have h24 := (hlog.atTop_div_const (by norm_num : (0 : ℝ) < 24)).eventually_ge_atTop (J₁ : ℝ)
    exact hpa.and ((hle hγX).and ((hle hgQ).and ((hle hγr).and ((hle hγt).and
      (h6.and (h13.and h24))))))
  obtain ⟨γ₀, hγ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hγev
  refine ⟨γ₀, hγ₀, (2 * (J₁ + 4)).toNat, ?_⟩
  intro γ hγ hγ0 M hM hrot m n' o K hnm ho hK s hsI g hg hg2 hmean R₁ ϑ hϑ
  obtain ⟨hpaγ, hγX', hgQ', hγr', hγt', e6, e13, e24⟩ := hsub ⟨hγ.1, hγ0⟩
  have hR0 : 0 ≤ R₁ := (abs_nonneg _).trans hϑ
  have hγ1 : γ ≤ 1 := hγ.2.trans (by norm_num)
  -- the scales
  set K' : ℤ := min ⌈|Real.logb 3 γ| / 24⌉ ((m - n') / 2 - 3) with hK'
  have hL₀ : 2 * (J₁ + 4) ≤ m - n' := by
    have := Int.self_le_toNat (2 * (J₁ + 4))
    omega
  have hJK : J₁ ≤ K' := le_min (Int.cast_le.1 (e24.trans (Int.le_ceil _))) (by omega)
  have hk0K : (k₀ : ℤ) ≤ K' := le_trans (le_trans (by omega) (le_max_right J₀ _)) hJK
  have hK'0 : 0 ≤ K' := le_trans (Int.natCast_nonneg _) hk0K
  have h2K : 2 * K' + 6 ≤ m - n' := by
    have := min_le_right ⌈|Real.logb 3 γ| / 24⌉ ((m - n') / 2 - 3)
    omega
  have hFK : F (γ, K') ≤ ε := hFle hpaγ (hJ₀ K' ((le_max_left J₀ _).trans hJK))
  set M' : ℤ := n' + K' with hM'
  set k : ℤ := m - o with hk
  have hM'k : M' ≤ k := by omega
  have hM'm : M' ≤ m := by omega
  have hlk : n' - K ≤ k := by omega
  have h9K : 3 * Cex ≤ (9 : ℝ) ^ (K' - k₀) := by
    refine hj.le.trans ?_
    rw [← zpow_natCast]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have := (le_max_right J₀ (k₀ + (j : ℤ))).trans hJK
    omega
  have h9up : (9 : ℝ) ^ K' ≤ 9 * γ ^ (-(1 / 12 : ℝ)) := by
    have h := Invariance.ltpar_nine_zpow_K_le hγ.1 (hγ.2.trans_lt (by norm_num)) (m - n' + 2)
    have e : Invariance.ltpar_K γ (m - n' + 2) = K' := by
      rw [hK', Invariance.ltpar_K]; congr 1; omega
    rw [e, zpow_add_one₀ (by norm_num)] at h
    linarith
  -- the diffusivities
  set τ : ℤ → ℝ := diffusiveTime M with hτ
  set σ : ℤ → ℝ := sigmaBar M with hσ
  have hσ0 (l : ℤ) : 0 < σ l := (Annealed.sigmaBar M l).2
  have hτσ (l : ℤ) : τ l = (3 : ℝ) ^ (2 * l) / σ l := rfl
  have hτ0 (l : ℤ) : 0 < τ l := div_pos (zpow_pos (by norm_num) _) (hσ0 l)
  have hcmp := htimes γ M hM hγt'
  have hs0' : 0 < s := hs.1.trans_le hsI.1
  set T : ℝ := s * τ n' with hT
  have hT0 : 0 < T := mul_pos hs0' (hτ0 n')
  -- the clock
  set N : ℕ := Nf γ with hN
  have hN1 : 1 ≤ N := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ.1 hγ1 (by norm_num)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ γ ^ (-(1 / 12 : ℝ)) := Nat.floor_le (Real.rpow_nonneg hγ.1.le _)
  set sig : Set.Ioi (0 : ℝ) :=
    ⟨(Annealed.sigmaBar M M' : ℝ),
      Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M M'⟩ with hsig
  have hsigσ : sig.1 = σ M' := rfl
  set Kr : ℝ := 144 * Cr / sminus * γ ^ (1 / 12 : ℝ) with hKr
  have hKr0 : 0 ≤ Kr := by
    have := Real.rpow_nonneg hγ.1.le (1 / 12 : ℝ)
    positivity
  set pex : ℝ := Real.exp (-(cex * (9 : ℝ) ^ (K' - k₀))) with hpex
  -- the resolvent constant
  have hKres : Cr * N * (8 * N / T) * τ M' * γ ^ (1 / 3 : ℝ) ≤ Kr := by
    have hratio : τ M' / τ n' ≤ 2 * (9 : ℝ) ^ K' := by
      have h := (hcmp n' M' (by omega)).2.1.2
      rwa [show M' - n' = K' by omega] at h
    have hN2 : (N : ℝ) ^ 2 ≤ γ ^ (-(1 / 6 : ℝ)) := by
      refine (pow_le_pow_left₀ hN0.le hNle 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.1.le]
      norm_num
    have hpow : γ ^ (-(1 / 6 : ℝ)) * γ ^ (-(1 / 12 : ℝ)) * γ ^ (1 / 3 : ℝ) =
        γ ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hγ.1, ← Real.rpow_add hγ.1]; norm_num
    have h13 : 0 ≤ γ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hγ.1.le _
    have hn : τ n' ≠ 0 := (hτ0 n').ne'
    have e : Cr * N * (8 * N / T) * τ M' * γ ^ (1 / 3 : ℝ) =
        8 * Cr / s * ((N : ℝ) ^ 2 * (τ M' / τ n') * γ ^ (1 / 3 : ℝ)) := by
      rw [hT]; field_simp
    have hmain : (N : ℝ) ^ 2 * (τ M' / τ n') * γ ^ (1 / 3 : ℝ) ≤ 18 * γ ^ (1 / 12 : ℝ) := by
      have h := mul_le_mul hN2 (hratio.trans (mul_le_mul_of_nonneg_left h9up zero_le_two))
        (div_nonneg (hτ0 M').le (hτ0 n').le) (Real.rpow_nonneg hγ.1.le _)
      refine (mul_le_mul_of_nonneg_right h h13).trans_eq ?_
      rw [← hpow]; ring
    rw [e, hKr]
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hs0 hsI.1) hmain
      (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (hτ0 M').le (hτ0 n').le)) h13)
      (by positivity)).trans_eq (by ring)
  -- the smoothing term
  have hsm : 2 * (2 ^ d * d * (3 : ℝ) ^ (n' - K) / Real.sqrt (sig.1 * T / 8)) ≤
      A * (3 : ℝ) ^ (-K) := by
    have h3n : (0 : ℝ) < 3 ^ n' := zpow_pos (by norm_num) _
    have hr : 0 < Real.sqrt sminus * 3 ^ n' / 4 := by
      have := Real.sqrt_pos.2 hs0
      positivity
    have hlow : Real.sqrt sminus * 3 ^ n' / 4 ≤ Real.sqrt (sig.1 * T / 8) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hσle : σ n' / 2 ≤ σ M' := by
        have := (hcmp n' M' (by omega)).1.1
        change 1 / 2 * σ n' ≤ σ M' at this
        linarith
      have e1 : sig.1 * T / 8 = σ M' / σ n' * (s * ((3 : ℝ) ^ n') ^ 2) / 8 := by
        have h2n : (3 : ℝ) ^ (2 * n') = ((3 : ℝ) ^ n') ^ 2 := by
          rw [mul_comm, zpow_mul, zpow_ofNat]
        rw [hsigσ, hT, hτσ, h2n]
        field_simp
      have h12 : 1 / 2 ≤ σ M' / σ n' := by
        rw [le_div_iff₀ (hσ0 n')]; linarith
      rw [e1, div_pow, mul_pow, Real.sq_sqrt hs0.le]
      have h := mul_le_mul h12 (mul_le_mul_of_nonneg_right hsI.1 (sq_nonneg ((3 : ℝ) ^ n')))
        (mul_nonneg hs0.le (sq_nonneg _)) (le_trans (by norm_num) h12)
      linarith
    have e : (3 : ℝ) ^ (n' - K) = 3 ^ n' * 3 ^ (-K) := by
      rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hr hlow)
      zero_le_two).trans_eq ?_
    rw [hA, e, pow_add]
    have := (Real.sqrt_pos.2 hs0).ne'
    field_simp
    ring
  -- the Brownian exit term
  have hbm : Real.exp (-(((3 : ℝ) ^ (M' - 1)) ^ 2 / (8 * sig.1 * T))) ≤
      Real.exp (-((3 : ℝ) ^ K' / (144 * splus))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hσle : σ M' ≤ 2 * (3 : ℝ) ^ K' * σ n' := by
      refine (hcmp n' M' (by omega)).1.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ zero_le_two) (hσ0 n').le)
      rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have e : ((M' : ℝ)) - n' = K' := by rw [hM']; push_cast; ring
      rw [e]
      exact mul_le_of_le_one_left (by exact_mod_cast hK'0) hγ1
    have h3K : (0 : ℝ) < 3 ^ K' := zpow_pos (by norm_num) _
    have h3n : (0 : ℝ) < 3 ^ n' := zpow_pos (by norm_num) _
    have e1 : (3 : ℝ) ^ (M' - 1) = 3 ^ n' * 3 ^ K' / 3 := by
      rw [zpow_sub_one₀ (by norm_num), hM', zpow_add₀ (by norm_num), div_eq_mul_inv]
    have h2n : (3 : ℝ) ^ (2 * n') = ((3 : ℝ) ^ n') ^ 2 := by rw [mul_comm, zpow_mul, zpow_ofNat]
    have e2 : 8 * sig.1 * T = 8 * σ M' * s * ((3 : ℝ) ^ n') ^ 2 / σ n' := by
      rw [hsigσ, hT, hτσ, h2n]; ring
    have hle : 8 * sig.1 * T ≤ 16 * splus * 3 ^ K' * ((3 : ℝ) ^ n') ^ 2 := by
      rw [e2, div_le_iff₀ (hσ0 n')]
      have h := mul_le_mul hσle hsI.2 hs0'.le
        (mul_nonneg (mul_nonneg zero_le_two h3K.le) (hσ0 n').le)
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ((3 : ℝ) ^ n'))
      linarith
    have hpos : 0 < 8 * sig.1 * T := mul_pos (mul_pos (by norm_num) sig.2) hT0
    rw [e1, div_le_div_iff₀ (by positivity) hpos]
    refine (mul_le_mul_of_nonneg_left hle h3K.le).trans_eq ?_
    ring
  -- the good event of a tile
  set f : (ℤ → ShellField d) → Vec d → ℝ≥0∞ := fun ω x ↦ ENNReal.ofReal
    (‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube (0 : Vec d) k) χ₀ T (g ω) ϑ x‖ ^ 2) with hf
  have hUo : IsOpen (cube (0 : Vec d) k) := by
    rw [IntermittentField.Dimension.cube_eq_ball]; exact Metric.isOpen_ball
  have hgm (ω : ℤ → ShellField d) : Measurable (g ω) := hg.comp measurable_prodMk_left
  have hf4 (ω : ℤ → ShellField d) (x : Vec d) : f ω x ≤ 4 := by
    rw [hf, show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    exact lldec3_norm_I_le hd hγ _ m ω hUo (hgm ω) (hg2 ω) hχs.continuous.measurable h0 h1 ϑ x
  set G : ℝ := 2 * A ^ 2 * (3 : ℝ) ^ (-(2 * K)) + (1 + R₁) ^ 2 * (2 * (a γ + b K') ^ 2) with hG
  set Bad : Vec d → Set (ℤ → ShellField d) := fun z ↦
    (OmegaReg d γ)ᶜ ∪ (Invariance.llclt1_qSet M Creg0 CA M' z (γ ^ (1 / 3 : ℝ)))ᶜ ∪
      (Invariance.llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n' + k₀) M' z)ᶜ with hBad
  have hgood (z : Vec d) (hz : cube z M' ⊆ cube (0 : Vec d) k) (ω : ℤ → ShellField d)
      (hω : ω ∉ Bad z) (x : Vec d) (hx : x ∈ cube z (M' - 1)) : f ω x ≤ ENNReal.ofReal G := by
    simp only [hBad, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hω
    obtain ⟨⟨hreg, hqS⟩, hexS⟩ := hω
    obtain ⟨hlow, hqE⟩ := hqS
    obtain ⟨hΞ, hex⟩ := hexS
    -- the exit bound at `t = 2T`
    have hexit' : (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime (cube z M') w ≤ ENNReal.ofReal (2 * T)} ≤
          ENNReal.ofReal pex := by
      have ht0 : 0 < 2 * T := mul_pos two_pos hT0
      have htle : 2 * T ≤ τ (n' + k₀) := by
        have h := Invariance.ltpar_two_sp_tau_le (σ := σ) (τ := τ) (γ := γ) (sp := splus) hσ0 hτσ
          (fun l' l hl ↦ (hcmp l' l hl).1.2) (hγ.2.trans (by norm_num)) n' k₀ hk4
        refine le_trans ?_ h
        rw [hT, mul_assoc 2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsI.2 (hτ0 n').le) zero_le_two
      have h9e : (3 : ℝ) ^ (2 * (M' - (n' + k₀))) = (9 : ℝ) ^ (K' - k₀) := by
        rw [show M' - (n' + (k₀ : ℤ)) = K' - k₀ by omega, zpow_mul]
        norm_num
      have h90 : (0 : ℝ) < 9 ^ (K' - (k₀ : ℤ)) := zpow_pos (by norm_num) _
      have hcond : Cex * exitThreshold M CregX CAX ε₀ M' z ω * (2 * T) ≤
          (3 : ℝ) ^ (2 * (M' - (n' + k₀))) * diffusiveTime M (n' + k₀) := by
        rw [h9e]
        refine mul_le_mul (le_trans ?_ h9K) htle ht0.le h90.le
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left hΞ (zero_le_one.trans hCex)
      refine (hex ω (Set.mem_insert _ _) (2 * T) ht0 htle hcond x
        (subset_closure hx)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      refine mul_le_mul_of_nonneg_left ?_ hcex.le
      rw [h9e, le_div_iff₀ ht0]
      exact mul_le_mul_of_nonneg_left htle h90.le
    have h := lldec3_pointwise hd hγ M m k hreg z M' hz hx hL h0 h1 (hgm ω) (hg2 ω) hlk
      (hmean ω hreg) hT0 hN1 sig (Real.exp_nonneg _) hKr0 hexit' (fun rate hrate F y ↦ by
        have hc := hres γ hγ hγr' M hM (γ ^ (1 / 3 : ℝ)) ⟨Real.rpow_pos_of_pos hγ.1 _, e13⟩ M' m
          hM'm z ⟨ω, hlow⟩ hqE hreg rate N F y
        refine hc.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hKres) (norm_nonneg _))
        have hscale : exitTimeScale M M' = τ M' := by
          change exitTimeScale M M' = (3 : ℝ) ^ (2 * M') / (Annealed.sigmaBar M M' : ℝ)
          rw [exitTimeScale, ← zpow_natCast, ← zpow_mul, mul_comm M', Nat.cast_ofNat]
        rw [hscale]
        have hτM := (hτ0 M').le
        have h13 : 0 ≤ γ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hγ.1.le _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate (mul_nonneg hCr.le hN0.le)) hτM) h13) ϑ
    refine ENNReal.ofReal_le_ofReal ?_
    set E : ℝ := a γ + b K' with hEdef
    have hbnd : ‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube (0 : Vec d) k) χ₀ T (g ω) ϑ x‖ ≤
        A * (3 : ℝ) ^ (-K) + (1 + R₁) * E := by
      refine h.trans ?_
      have hbm' := mul_le_mul_of_nonneg_left hbm
        (show (0 : ℝ) ≤ 8 * d from mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have hrest : 2 * pex + 12 / N + 4 * Kr + 8 * d * Real.exp (-((3 : ℝ) ^ K' / (144 * splus))) ≤
          (1 + R₁) * (2 * pex + 12 / N + 4 * Kr +
            8 * d * Real.exp (-((3 : ℝ) ^ K' / (144 * splus)))) := by
        refine le_mul_of_one_le_left ?_ (le_add_of_nonneg_right hR0)
        have : 0 ≤ pex := Real.exp_nonneg _
        positivity
      have hlast : 2 * (D * (1 + |ϑ|)) / Real.sqrt N ≤ (1 + R₁) * (2 * D / Real.sqrt N) := by
        rw [show (1 + R₁) * (2 * D / Real.sqrt N) = 2 * (D * (1 + R₁)) / Real.sqrt N by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hϑ) hD0) zero_le_two) (Real.sqrt_nonneg _)
      have e : (1 + R₁) * E = (1 + R₁) * (2 * pex + 12 / N + 4 * Kr +
          8 * d * Real.exp (-((3 : ℝ) ^ K' / (144 * splus)))) +
          (1 + R₁) * (2 * D / Real.sqrt N) := by
        rw [← mul_add, hEdef]
        congr 1
        simp only [ha, hb, hKr, hpex, hN]
        ring
      rw [e]
      change 2 * pex + 12 / N + 4 * Kr + _ + _ + 2 * (D * (1 + |ϑ|)) / Real.sqrt N ≤ _
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hbnd 2
    refine h2.trans (add_sq_le.trans ?_)
    have e3 : ((3 : ℝ) ^ (-K)) ^ 2 = (3 : ℝ) ^ (-(2 * K)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [hG, mul_pow, mul_pow, e3]
    exact le_of_eq (by ring)
  -- the probability of the bad event
  have hbad (z : Vec d) : M.P.toMeasure (Bad z) ≤ ENNReal.ofReal (2 * q γ + 2 * e γ) := by
    obtain ⟨hMγ, hcs⟩ := liabk5_isShellModel hM
    have hreg : M.P.toMeasure (OmegaReg d γ)ᶜ = 0 := by
      have hP : ShellLaw d γ cstar M.P := by
        subst hMγ
        exact ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, hcs⟩
      exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
        (Model.omegaReg_measure_eq_one M.P hP)
    have hqb : M.P.toMeasure (Invariance.llclt1_qSet M Creg0 CA M' z (γ ^ (1 / 3 : ℝ)))ᶜ ≤
        ENNReal.ofReal (2 * q γ) := by
      refine lldec3_prob_qSet M Creg0 CA M' z _ ?_
      have hg' : M.gamma ≤ gQ := hMγ.trans_le hgQ'
      have hep : γ ^ (1 / 3 : ℝ) ∈
          Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2)) (1 / 4) := by
        rw [hMγ]
        refine ⟨?_, e13⟩
        have hsq : Real.sqrt γ = γ ^ (1 / 3 : ℝ) * γ ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add hγ.1, Real.sqrt_eq_rpow]; norm_num
        have h := mul_le_mul_of_nonneg_left e6 (Real.rpow_nonneg hγ.1.le (1 / 3 : ℝ))
        rw [mul_one] at h
        refine le_trans (le_of_eq ?_) h
        rw [hsq]
        change Cfl * _ * |Real.log γ| ^ (7 / 2 : ℝ) = _
        ring
      have h := hQ' M hcs hg' _ hep M' z
      have hrate : cQ * (γ ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * M.gamma⁻¹ * |Real.log M.gamma| ^ (-6 : ℤ) =
          cQ * (γ ^ (1 / 3 : ℝ) * |Real.log γ| ^ (6 : ℝ))⁻¹ := by
        have h : (γ ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * γ⁻¹ = (γ ^ (1 / 3 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.1.le, ← Real.rpow_neg_one,
            ← Real.rpow_add hγ.1, ← Real.rpow_neg hγ.1.le]
          norm_num
        have h6 : |Real.log γ| ^ (-6 : ℤ) = (|Real.log γ| ^ (6 : ℝ))⁻¹ := by
          rw [zpow_neg, Real.rpow_ofNat, zpow_ofNat]
        rw [hMγ, h6, mul_inv, ← h]
        ring
      rw [hrate] at h
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact h
    have hxb : M.P.toMeasure
        (Invariance.llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n' + k₀) M' z)ᶜ ≤
          ENNReal.ofReal (2 * e γ) := by
      have hX := hE γ hγ hγX' M hM hrot
      have htail := (hX.1 M' z).2.2.2.1 3 le_rfl
      have has := ae_iff.1 (hX.2 m (n' + k₀) (by omega) M' (by omega) z)
      have e3 : Real.exp (-(3 / (Cx * γ * |Real.log γ| ^ 6))) = e γ := by
        simp only [he, Real.rpow_one, Real.rpow_ofNat]
        congr 2
        rw [mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (3 / Cx)]
      rw [e3] at htail
      refine (measure_mono (t := {ω | 3 < exitThreshold M CregX CAX ε₀ M' z ω} ∪ _)
        fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans (by rw [has, add_zero]; exact htail))
      by_contra h
      rw [Set.mem_union, not_or] at h
      exact hω ⟨not_lt.1 h.1, not_not.1 h.2⟩
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (Real.exp_nonneg _))
      (mul_nonneg zero_le_two (Real.exp_nonneg _))]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans ?_) hxb)
    rw [hreg, zero_add]
    exact hqb
  -- the tiling
  have hl : M' - 1 ≤ k := by omega
  have : Fintype (cellIndex d (M' - 1) k) :=
    (AnomalousScaling.Weighted.finite_cellIndex_window hl).fintype
  set z : cellIndex d (M' - 1) k → Vec d := fun y ↦ latticePt (M' - 1) y.1 with hz
  set V : ℝ≥0∞ := volume (cube (0 : Vec d) (M' - 1)) with hV
  have hVy (y : cellIndex d (M' - 1) k) : volume (cube (z y) (M' - 1)) = V :=
    lipeu_volume_cube _ _ _
  have hVsum : ∑ _y : cellIndex d (M' - 1) k, V = volume (cube (0 : Vec d) k) := by
    rw [lipeu_volume_cube_eq hl (0 : Vec d), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  classical
  set S : Finset (cellIndex d (M' - 1) k) :=
    Finset.univ.filter fun y ↦ ¬ cube (z y) M' ⊆ cube (0 : Vec d) k with hS
  set B : cellIndex d (M' - 1) k → Set (ℤ → ShellField d) := fun y ↦
    toMeasurable M.P.toMeasure (Bad (z y)) with hB
  have hpt (ω : ℤ → ShellField d) : ∫⁻ x in cube (0 : Vec d) k, f ω x ≤
      ∑ y, V * (ENNReal.ofReal G + (B y).indicator (fun _ ↦ 4) ω + if y ∈ S then 4 else 0) := by
    rw [lipeu_lintegral_cube_eq_sum hl (0 : Vec d)]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have ez : (0 : Vec d) + (3 : ℝ) ^ (M' - 1) • (fun i ↦ (y.1 i : ℝ)) = z y := by
      rw [zero_add]; rfl
    rw [ez, ← hVy y, mul_comm (volume _), ← setLIntegral_const]
    have hm : MeasurableSet (cube (z y) (M' - 1)) := by
      rw [IntermittentField.Dimension.cube_eq_ball]; exact measurableSet_ball
    refine setLIntegral_mono' hm fun x hx ↦ ?_
    by_cases hy : y ∈ S
    · rw [ite_eq_left hy]
      exact (hf4 ω x).trans le_add_self
    rw [ite_eq_right hy, add_zero]
    by_cases hω : ω ∈ B y
    · rw [Set.indicator_of_mem hω]
      exact (hf4 ω x).trans le_add_self
    rw [Set.indicator_of_notMem hω, add_zero]
    refine hgood (z y) ?_ ω (fun h ↦ hω (subset_toMeasurable _ _ h)) x hx
    simpa [hS] using hy
  have hcollar : ∑ y ∈ S, V ≤
      ENNReal.ofReal (2 * d * ((3 : ℝ) ^ K')⁻¹) * volume (cube (0 : Vec d) k) := by
    have h := lldec3_collar (d := d) hM'k S fun y hy ↦ (Finset.mem_filter.1 hy).2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ ↦ (hVy y).symm))
      (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    rw [← zpow_neg]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
      (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  have hBm (y : cellIndex d (M' - 1) k) : MeasurableSet (B y) := measurableSet_toMeasurable _ _
  have hint (y : cellIndex d (M' - 1) k) :
      ∫⁻ ω, V * (ENNReal.ofReal G + (B y).indicator (fun _ ↦ 4) ω + if y ∈ S then 4 else 0)
          ∂M.P.toMeasure ≤
        V * ENNReal.ofReal (G + 4 * (2 * q γ + 2 * e γ)) + 4 * if y ∈ S then V else 0 := by
    have hVt : V ≠ ⊤ := by
      rw [hV, IntermittentField.Dimension.cube_eq_ball]; exact measure_ball_lt_top.ne
    have hqe : 0 ≤ 2 * q γ + 2 * e γ :=
      add_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))
        (mul_nonneg zero_le_two (Real.exp_nonneg _))
    have hG0 : 0 ≤ G := by
      have : (0 : ℝ) < 3 ^ (-(2 * K)) := zpow_pos (by norm_num) _
      positivity
    have hm : Measurable fun ω ↦ (B y).indicator (fun _ ↦ (4 : ℝ≥0∞)) ω :=
      measurable_const.indicator (hBm y)
    rw [lintegral_const_mul' _ _ hVt, lintegral_add_right _ measurable_const,
      lintegral_add_left measurable_const, lintegral_indicator_const (hBm y), lintegral_const,
      lintegral_const, measure_univ, mul_one, mul_one, mul_add,
      ENNReal.ofReal_add hG0 (mul_nonneg (by norm_num) hqe), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    refine add_le_add (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right ?_ _)) _)
      (le_of_eq ?_)
    · rw [hB, measure_toMeasurable]
      exact hbad (z y)
    · split_ifs
      · exact mul_comm _ _
      · simp
  have hmeas (y : cellIndex d (M' - 1) k) : Measurable fun ω ↦
      V * (ENNReal.ofReal G + (B y).indicator (fun _ ↦ 4) ω + if y ∈ S then 4 else 0) := by
    have hm : Measurable ((B y).indicator fun _ ↦ (4 : ℝ≥0∞)) := measurable_const.indicator (hBm y)
    exact ((hm.const_add _).add_const _).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun y _ ↦ hmeas y]
  refine (Finset.sum_le_sum fun y _ ↦ hint y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hVsum, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter]
  refine (add_le_add le_rfl (mul_le_mul_right hcollar 4)).trans ?_
  have hqe : 0 ≤ 2 * q γ + 2 * e γ :=
    add_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))
      (mul_nonneg zero_le_two (Real.exp_nonneg _))
  have hG0 : 0 ≤ G := by
    have : (0 : ℝ) < 3 ^ (-(2 * K)) := zpow_pos (by norm_num) _
    positivity
  have h3K : (0 : ℝ) ≤ 2 * d * ((3 : ℝ) ^ K')⁻¹ :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      (inv_nonneg.2 (zpow_nonneg (by norm_num) _))
  rw [← mul_assoc (4 : ℝ≥0∞), mul_comm (4 * _), mul_comm (4 : ℝ≥0∞),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul h3K, ← mul_add,
    ← ENNReal.ofReal_add (add_nonneg hG0 (mul_nonneg (by norm_num) hqe))
      (mul_nonneg h3K (by norm_num))]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have hR1 : 1 ≤ (1 + R₁) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right hR0)
  have hrest : 4 * (2 * q γ + 2 * e γ) + 2 * d * ((3 : ℝ) ^ K')⁻¹ * 4 ≤
      (1 + R₁) ^ 2 * (4 * (2 * q γ + 2 * e γ) + 8 * d * ((3 : ℝ) ^ K')⁻¹) := by
    refine le_trans (le_of_eq (by ring)) (le_mul_of_one_le_left
      (add_nonneg (mul_nonneg (by norm_num) hqe) ?_) hR1)
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (inv_nonneg.2 (zpow_nonneg (by norm_num) _))
  have hlast := mul_le_mul_of_nonneg_left hFK (sq_nonneg (1 + R₁))
  simp only [hF, mul_add] at hlast
  simp only [mul_add] at hrest
  rw [hG]
  linarith

end LagrangianIntermittency.Decay
