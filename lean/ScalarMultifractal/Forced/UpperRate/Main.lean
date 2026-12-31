module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Second.Pass2.Integrate
import QuenchedIntermittency.Ext.Inc.Upper
import ScalarMultifractal.Forced.Exponents.Main
import ScalarMultifractal.Forced.Increments.Main
import ScalarMultifractal.Forced.UpperRate.Annealed
import ScalarMultifractal.Forced.UpperRate.Cells
import ScalarMultifractal.Forced.UpperRate.Increments
import ScalarMultifractal.Forced.UpperRate.Version
import ScalarMultifractal.Forced.Window.Main
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Thin.Rates.Logs

/-!
# The upper rates of the forced scalar

`sections/14-forced.tex:106-116` (proof of Theorem 3.21(a) and (e.fo.annealed), printed Section 13).
`θ` is any family of continuous versions of the inviscid resolvent of `f` for the reversed shells.
Lemma 13.4 bounds the mean cell averages of `|(∇θ)_Q|^p` by `𝒮⁰_p`, hence by the rate `ξ_p`; the
almost sure and the annealed rates follow.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The upper rate of the inviscid structure function. -/
private theorem eventually_structureFn_le {M : ABKModel d} {p x : ℝ} (h : IsInviscidExponent M p x)
    {e' : Vec d}
    (he' : vecNorm e' = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, inviscidStructureFn M e' p ((k : ℤ) + 2)
      (by omega) ≤ (3 : ℝ≥0∞) ^ ((x + ε) * (k + 2)) := by
  filter_upwards
    [(h e' he').eventually_le_const (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right x hε))] with k hk
  have hH : 0 < ((k : ℝ) + 2) * Real.log 3 := by positivity
  refine ((Thin.Rates.rate_le_iff hH).1 hk).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num),
    Real.rpow_def_of_pos (by norm_num)]
  congr 2
  ring

/-- Upper power bounds for small radii give the lower limit of the logarithmic slope; `log 0 = -∞`
and the slope of a vanishing quantity is `+∞`. -/
private theorem le_liminf_log_slope {F : ℝ → ℝ≥0∞} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, F r ≤ ENNReal.ofReal (r ^ (a - ε))) :
    (a : EReal) ≤ liminf (fun r ↦ ENNReal.log (F r) * (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) := by
  have h1 := Inc.qiinc_liminf_of_upper_power (I := fun r ↦ F r.val) fun ε hε ↦
    tendsto_comap.eventually (h ε hε)
  have hmap : map Subtype.val (comap (Subtype.val : Set.Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ)) →
    ℝ) (𝓝[>] 0)) = 𝓝[>] (0 : ℝ) :=
    map_comap_of_mem (by rw [Subtype.range_coe]; exact Ioc_mem_nhdsGT (by positivity))
  rwa [← hmap]

/-- The means of the cell averages of `|(∇θ)_Q|^p` over the cells of `□_m` have the upper rate
`ξ_p`: Lemma 13.4 for the window with inner cube `□_m`. -/
private theorem eventually_mean_cellAvg_le {M : ABKModel d} {p x : ℝ}
    (hx : IsInviscidExponent M p x) {e' : Vec d}
    (he' : vecNorm e' = 1) {θ : (ℤ → ShellField d) → Vec d → ℝ} (m : ℤ) {K : ℝ}
    (hK : ∀ (n : ℤ) (hn : n + 2 ≤ m + 2),
      ∫⁻ ω, ENNReal.ofReal
        (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt (m + 2 - 2) 0) (m + 2 - 2)}
        fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n (θ ω)) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal K * inviscidStructureFn M e' p (m + 2 - n)
            (by omega)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) m) fun y ↦
      vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (θ ω)) ^ p) ∂M.P.toMeasure ≤
        3 ^ ((x + ε) * N) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_structureFn_le hx he' (half_pos hε))
  filter_upwards [Increments.eventually_mul_three_rpow_le (show x + ε / 2 < x + ε by linarith)
    (ENNReal.ofReal_ne_top (r := K)) ((m : ℝ) + 2), eventually_ge_atTop (k₀ + (-m).toNat)] with
      N hN hN'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m + 2 - -(N : ℤ) = (k : ℤ) + 2 := ⟨(m + N).toNat, by omega⟩
  have hset : {z : Fin d → ℤ | latticePt (-N) z ∈ cube (latticePt (m + 2 - 2) 0) (m + 2 - 2)} =
    cellIndex d (-N) m := by
    ext z
    rw [Increments.mem_cellIndex_iff_latticePt, add_sub_cancel_right,
      show latticePt m (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]]
    rfl
  have h := hK (-N) (by omega)
  rw [hset] at h
  have hS : inviscidStructureFn M e' p (m + 2 - -(N : ℤ))
    (by omega) ≤ (3 : ℝ≥0∞) ^ ((x + ε / 2) * (N + ((m : ℝ) + 2))) := by
    simp only [hk]
    refine (hk₀ k (by omega)).trans_eq ?_
    have hk' : (k : ℝ) = N + m := by
      have : (k : ℤ) = N + m := by omega
      exact_mod_cast this
    rw [hk']
    congr 1
    ring
  exact h.trans ((mul_le_mul' le_rfl hS).trans hN)

/-- **The upper rates of the forced scalar** (`sections/14-forced.tex:106-116`). There are
`c, γ₀ > 0`, depending only on `d`, `c_*`, `κ`, such that for `γ ≤ γ₀`, every law, every
`P ≤ c (γh)^{-1/2}`, `ξ_p` the exponent of the cell moments on `[2, P]`, every `λ > 0`,
`f ∈ C₀ ∩ L²` and every family `θ` of continuous versions of the inviscid resolvent of `f` for the
reversed shells:
* almost surely, for all real `p ∈ [2, P]`, the averages of `|(∇θ)_Q|^p` over the cells of scale
  `-N` of any `□_m` are at most `3^{(ξ_p + ε)N}` for large `N`;
* almost surely, for all continuous `χ ≥ 0` with compact support and all real `p ∈ [2, P]`, the
  lower limit as `r ↓ 0` of `log sup_v ∫ χ(x) |θ(x + rv) - θ(x)|^p dx / log r` is at least `p - ξ_p`
  (in `EReal`; the quotient is `+∞` if the supremum is `0`);
* for such `χ` and `p`, the mean of `sup_v ∫ χ(x) |θ(x + rv) - θ(x)|^p dx` is at most
  `r^{p - ξ_p - ε}` for small `r`. -/
theorem forcedScalar_upper_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γ0 : ℝ, 0 < c ∧ 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ P : ℝ, P ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ ξe : ℝ → ℝ,
      (∀ p ∈ Set.Icc 2 P, IsInviscidExponent M p (ξe p)) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ θ : (ℤ → ShellField d) → Vec d → ℝ,
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      let S : (Vec d → ℝ) → ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun χ p r ω ↦
        ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|θ ω (x + r • WithLp.ofLp v.1) - θ ω x| ^ p)
      (∀ᵐ ω ∂M.P.toMeasure, ∀ p ∈ Set.Icc 2 P, ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop,
        cellAvg (cellIndex d (-N) m)
          (fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (θ ω)) ^ p) ≤
          (3 : ℝ) ^ ((N : ℝ) * (ξe p + ε))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        ∀ p ∈ Set.Icc 2 P, ((p - ξe p : ℝ) : EReal) ≤
          liminf (fun r ↦ ENNReal.log (S χ p r ω) * (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0)) ∧
      ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        ∀ p ∈ Set.Icc 2 P, ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∫⁻ ω, S χ p r ω ∂M.P.toMeasure ≤ ENNReal.ofReal (r ^ (p - ξe p - ε)) := by
  obtain ⟨C, Cδ, cw, -, -, hcw, γ₁, hγ₁, hγ₁', HW⟩ := forcedScalar_window_moment_le d hd cstar
    hcstar κ hκ
  obtain ⟨c₀, _, hc₀, -, HE⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  obtain ⟨γ₂, _, hγ₂0, hγ₂1, -, HE⟩ := HE (min cw c₀) ⟨lt_min hcw hc₀, min_le_right _ _⟩
  obtain ⟨γ₃, hγ₃, -, HV⟩ := exists_measurable_forcedScalar d hd cstar hcstar.1
  refine ⟨min cw c₀, min γ₁ (min γ₂ γ₃), lt_min hcw hc₀,
    lt_min hγ₁ (lt_min (hγ₂0.trans_le hγ₂1) hγ₃),
    (min_le_left _ _).trans hγ₁', fun γ hγ hle M hM hrot P hP ξe hξe lam hlam f hfc hf0 hf θ hθ ↦
      ?_⟩
  simp only [le_min_iff] at hle
  have hh : (0 : ℝ) ≤ (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have h0 : (0 : ℤ) ≤ blockLength κ γ :=
      Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
    have : (0 : ℝ) ≤ blockLength κ γ := by exact_mod_cast h0
    have := hγ.1
    positivity
  -- the exponents
  obtain ⟨ξ, hξiff, hξc, -, hξb, -⟩ := (HE γ hγ.1 hle.2.1).2 M hM hrot
  have hsub : Set.Icc 2 P ⊆ Set.Icc 2 (min cw c₀ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))) :=
    Set.Icc_subset_Icc_right hP
  have hξeq : Set.EqOn ξ ξe (Set.Icc 2 P) := fun p hp ↦ ((hξiff p (hsub hp) _).1 (hξe p hp)).symm
  have hconv : ConvexOn ℝ (Set.Icc 2 P) ξe := (hξc.subset hsub (convex_Icc _ _)).congr hξeq
  have hb (p) (hp : p ∈ Set.Icc 2 P) : 0 < ξe p ∧ ξe p < p / 2 := hξeq hp ▸ hξb p (hsub hp)
  -- the measurable version
  obtain ⟨θ', hm, hc, -, he⟩ := HV γ hγ hle.2.2 M hM lam hlam f hfc hf0 hf θ hθ
  have hu : Measurable (Function.uncurry θ') :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun x ω ↦ θ' ω x) hc hm).comp
      measurable_swap
  have hθ' : ∀ᵐ ω ∂M.P.toMeasure, Continuous (θ' ω) ∧ θ' ω =ᵐ[volume] (inviscidResolvent hd hγ
      (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) := by
    filter_upwards [hθ, he] with ω h1 h2
    rwa [← h2]
  have hmean (p) (hp : p ∈ Set.Icc 2 P) (m : ℤ) (ε : ℝ) (hε : 0 < ε) :=
    eventually_mean_cellAvg_le (hξe p hp) (bkrem_vecNorm_single ⟨0, by omega⟩) m
      (fun n hn ↦ HW γ hγ hle.1 M hM hrot p hp.1
        (hp.2.trans (hP.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh))) lam hlam f hfc hf0
          hf θ' hθ' _
        (bkrem_vecNorm_single ⟨0, by omega⟩) n (m + 2) hn 0) hε
  have hcell := ae_forall_eventually_cellAvg_le hu hconv (fun p hp ↦ (hb p hp).1.le) hmean
  intro S
  have hS {ω} (hω : Continuous (θ ω)) {χ : Vec d → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x)
      {p : ℝ} (hp : 2 ≤ p) (r : ℝ)
        : S χ p r ω = ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ENNReal.ofReal (∫ x, χ x * |θ ω (x + r • WithLp.ofLp v.1) - θ ω x| ^ p) :=
    iSup_congr fun v ↦ lintegral_window_increment_eq hω hχ hχc h0 r _ (by linarith)
  refine ⟨?_, ?_, fun χ hχ hχc h0 p hp ε hε ↦ ?_⟩
  · filter_upwards [hcell, he] with ω h1 h2
    rwa [h2]
  · filter_upwards [hcell, he, hθ] with ω h1 h2 h3 χ hχ hχc h0 p hp
    rw [← h2] at h1
    refine le_liminf_log_slope fun ε hε ↦ ?_
    filter_upwards [eventually_integral_window_increment_le hd h3.1 hχ hχc hp.1 (hb p hp).1.le
      (hb p hp).2 (h1 p hp) ε hε]
      with r hr
    rw [hS h3.1 hχ hχc h0 hp.1]
    exact iSup_le fun v ↦ ENNReal.ofReal_le_ofReal (hr _ (extwo_vecNorm_sphere v))
  · have hap : ξe p < p := (hb p hp).2.trans (by linarith [hp.1])
    filter_upwards [eventually_lintegral_iSup_increment_le hd hu hc hχ hχc hp.1 hap (hmean p hp) ε
      hε] with r hr
    refine (lintegral_congr_ae ?_).trans_le hr
    filter_upwards [he, hθ] with ω h2 h3
    rw [hS h3.1 hχ hχc h0 hp.1, h2]

end ScalarMultifractal.Forced
