module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
public import QuenchedIntermittency.Separation.Background.Errors.Sizes
import QuenchedIntermittency.Separation.Background.Errors.Arith
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.LocalStability.Modified34.Modified
import AnomalousScaling.Prelim.Count.Diffusivity
import AnomalousScaling.Prelim.Count.Perturbation
import AnomalousScaling.Prelim.Count.WhitneyError
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Root.Defs.Sigma
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde

/-!
# The coarse `𝔍` on the Whitney cubes (*Quenched intermittency*, Lemma 10.1)

`sections/08-separation.tex:18-19`: on `𝖦`, `ℰ_s(Q; a_{j-2}, σ̄_{j-2})² ≤ T γ 3^{sg}` and the shell
bound `M_k(□_r)² ≤ T 3^{s(r-k)_+}` give `𝔍(Q; ã, σ̄_r) ≤ C γ 3^{(3/128) g}` for `Q ∈ 𝒲_{i,j}`, `i ≤ r`,
`Q ⊆ □_r`, `g = r - j`, where `ã = a_m - (k_m - k_r)_{□_r}`.  (The paper has `3^{14 s g}` through its
sharper ratio bound; here the exponents `3^{g/256}` of AZ's `pre_count_diffusivity` are not needed,
the root bound (e.root.sigma) for the ratio and AZ's `pre_count_centered_perturbation` are used.)
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The bound `√T 3^{s (r-k)_+ / 2}` on `M_k(□_r)` on the good event (08:17). -/
@[expose] noncomputable def qibZetaBound (T : ℝ) (r : ℤ) (k : ℤ) : ℝ :=
  Real.sqrt T * (3 : ℝ) ^ (qibS * max ((r : ℝ) - k) 0 / 2)

/-- `3^{g/2048}`-type monotonicity: `3^a ≤ 3^b` for `a ≤ b`. -/
private theorem rpow3_le {a b : ℝ} (h : a ≤ b) : (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The exponent bookkeeping: with `F = 3^{g/512}` and `γ ≤ 1/512`,
`3^{(g+1)/2048} 3^{γ g} (g + 2 + c) ≤ 3 (702 + c) F²` and `(g + 18) 3^{γ(g+2)} ≤ 2154 F²`. -/
private theorem qibackA_exponents {g γ : ℝ} (hg : 0 ≤ g) (hγ : γ ≤ 1 / 512)
    (c : ℝ) (hc : 0 ≤ c) :
    (3 : ℝ) ^ ((g + 1) / 2048) * (3 : ℝ) ^ (γ * g) * (g + 2 + c) ≤
      3 * (702 + c) * ((3 : ℝ) ^ (g / 512)) ^ 2 ∧
    (g + 18) * (3 : ℝ) ^ (γ * (g + 2)) ≤ 2154 * ((3 : ℝ) ^ (g / 512)) ^ 2 := by
  have hF2 : ((3 : ℝ) ^ (g / 512)) ^ 2 = (3 : ℝ) ^ (8 * g / 2048) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have h3 : (3 : ℝ) ^ (1 / 2048 : ℝ) ≤ 3 := by
    calc (3 : ℝ) ^ (1 / 2048 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := rpow3_le (by norm_num)
      _ = 3 := Real.rpow_one 3
  have hp := qibackA_poly_le (g := g) (c := 2 + c) hg (by linarith only [hc])
  have hp' := qibackA_poly_le (g := g) (c := 18) hg (by norm_num)
  have hA : (3 : ℝ) ^ ((g + 1) / 2048) ≤ 3 * (3 : ℝ) ^ (g / 2048) := by
    rw [show (g + 1) / 2048 = 1 / 2048 + g / 2048 by ring, Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by norm_num) _)
  have hB : (3 : ℝ) ^ (γ * g) ≤ (3 : ℝ) ^ (4 * g / 2048) :=
    rpow3_le (by nlinarith only [hγ, hg])
  have hB' : (3 : ℝ) ^ (γ * (g + 2)) ≤ 3 * (3 : ℝ) ^ (4 * g / 2048) := by
    have h3' : (3 : ℝ) ^ (1 / 256 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 256 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := rpow3_le (by norm_num)
        _ = 3 := Real.rpow_one 3
    calc (3 : ℝ) ^ (γ * (g + 2)) ≤ (3 : ℝ) ^ (1 / 256 + 4 * g / 2048) :=
          rpow3_le (by nlinarith only [hγ, hg])
      _ ≤ 3 * (3 : ℝ) ^ (4 * g / 2048) := by
          rw [Real.rpow_add (by norm_num)]
          exact mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg (by norm_num) _)
  have e8 : (3 : ℝ) ^ (g / 2048) * (3 : ℝ) ^ (4 * g / 2048) * (3 : ℝ) ^ (3 * g / 2048) =
      (3 : ℝ) ^ (8 * g / 2048) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have e7 : (3 : ℝ) ^ (4 * g / 2048) * (3 : ℝ) ^ (3 * g / 2048) ≤ (3 : ℝ) ^ (8 * g / 2048) := by
    rw [← Real.rpow_add (by norm_num)]
    exact rpow3_le (by linarith only [hg])
  have p1 := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (g / 2048)
  have p2 := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (4 * g / 2048)
  have p3 := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (3 * g / 2048)
  rw [hF2]
  refine ⟨?_, ?_⟩
  · calc (3 : ℝ) ^ ((g + 1) / 2048) * (3 : ℝ) ^ (γ * g) * (g + 2 + c)
        ≤ (3 * (3 : ℝ) ^ (g / 2048)) * (3 : ℝ) ^ (4 * g / 2048) *
          ((702 + c) * (3 : ℝ) ^ (3 * g / 2048)) := by
          refine mul_le_mul (mul_le_mul hA hB (Real.rpow_nonneg (by norm_num) _) (by positivity))
            (by linarith only [hp]) (by linarith only [hg, hc]) (by positivity)
      _ = 3 * (702 + c) * ((3 : ℝ) ^ (g / 2048) * (3 : ℝ) ^ (4 * g / 2048) *
          (3 : ℝ) ^ (3 * g / 2048)) := by ring
      _ = _ := by rw [e8]
  · calc (g + 18) * (3 : ℝ) ^ (γ * (g + 2))
        ≤ ((700 + 18) * (3 : ℝ) ^ (3 * g / 2048)) * (3 * (3 : ℝ) ^ (4 * g / 2048)) :=
          mul_le_mul hp' hB' (Real.rpow_nonneg (by norm_num) _) (by positivity)
      _ = 2154 * ((3 : ℝ) ^ (4 * g / 2048) * (3 : ℝ) ^ (3 * g / 2048)) := by ring
      _ ≤ 2154 * (3 : ℝ) ^ (8 * g / 2048) := by gcongr

private theorem qibackA_exp3 {g : ℝ} (hg : 0 ≤ g) :
    (3 : ℝ) ^ ((g + 1) / 2048) ≤ 3 * (3 : ℝ) ^ (g / 512) := by
  rw [show (g + 1) / 2048 = 1 / 2048 + g / 2048 by ring, Real.rpow_add (by norm_num)]
  refine mul_le_mul ?_ (rpow3_le (by linarith only [hg])) (Real.rpow_nonneg (by norm_num) _)
    (by norm_num)
  calc (3 : ℝ) ^ (1 / 2048 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := rpow3_le (by norm_num)
    _ = 3 := Real.rpow_one 3

/-- **(Lemma 10.1, the coarse `𝔍` on the Whitney cubes.)** For `T ≥ 1` there are `C ≥ 1` and `γ₀ > 0`
(depending only on `d`, `c*`, `T`) such that for `γ ≤ γ₀`, `ω` in the lower-tail good set, integers `r ≤ m`:
if `ℰ_s(Q; a_{j-2}, σ̄_{j-2})² ≤ T γ 3^{s(r-j)}` for the cubes `Q = y + □_j` of the families `𝒲_{ι,j}`,
`ι ≤ r`, inside `□_r`, and the shells satisfy `M_k(□_r) ≤ √T 3^{s (r-k)_+/2}`, then
`𝔍(Q; ã, σ̄_r) ≤ C γ 3^{(3/128)(r-j)}` for these cubes. -/
theorem qibackA_coarseJ_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ r m : ℤ, r ≤ m →
      (∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j → cube y j ⊆ cube 0 r →
        homogErrorS qibS 1 y j (fun z ↦ coeffField M.nu (j - 2) ω z) (sigmaBar M (j - 2)) ^ 2 ≤
          T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j))) →
      (∀ k ≤ m, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k)) →
      ∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j → cube y j ⊆ cube 0 r →
        coarseJ (cube y j) (qibTilde M.nu ω m r) (sigmaBar M r) ≤
          C * γ * (3 : ℝ) ^ (3 / 128 * ((r : ℝ) - j)) := by
  obtain ⟨Cr, γr, hCr, hγr, hγr512, hr⟩ := Prelim.pre_count_diffusivity d cstar hcstar
  obtain ⟨Cs, γs, hCs, hγs, hs⟩ := Root.sigmaBar_root_bounds d hcstar
  obtain ⟨Cp, hCp, hp⟩ := pre_count_centered_perturbation hd
  have hT0 : 0 < T := by linarith only [hT]
  set K₀ : ℝ := 1 + 4000 * (Cr + Cs) * (1 + Real.sqrt d) with hK₀
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hK₁ : 1 ≤ K₀ := by rw [hK₀]; nlinarith only [hCr, hCs, hsd]
  set C₀ : ℝ := 3 * (2 * ((1 + 2 * K₀) * (Cp * (2 + K₀) ^ 2 * K₀) + K₀)) ^ 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨max 1 (C₀ * (2 * T + 1)), min (min γr γs) (1 / T), le_max_left _ _,
    lt_min (lt_min hγr hγs) (by positivity), ?_⟩
  intro γ M hM hγ₀ ω hω r m hrm hE hZ ι hι j y hy hsub
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγr' : γ ≤ γr := hγ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγT : γ ≤ 1 / T := hγ₀.trans (min_le_right _ _)
  have hγ512 : γ ≤ 1 / 512 := hγr'.trans hγr512
  have hCd : 100 ≤ qibCd d := by
    have h1 := qibCd_ge d
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    linarith only [h1, h2]
  have hj : j ≤ r := by
    have := add_five_le_of_mem_whitneyCentres hCd hy
    lia
  set g : ℝ := (r : ℝ) - j with hgdef
  have hg : 0 ≤ g := sub_nonneg.2 (Int.cast_le.2 hj)
  set F : ℝ := (3 : ℝ) ^ (g / 512) with hFdef
  have hF : 1 ≤ F := Real.one_le_rpow (by norm_num) (by positivity)
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  set u : ℝ := Real.sqrt (T * γ) with hu
  set a : ℝ := Real.sqrt γ with ha
  have hTγ : T * γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγT hT0.le
    rwa [mul_one_div_cancel hT0.ne'] at this
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hTγ
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hγ512.trans (by norm_num))
  have hua : a ≤ u := Real.sqrt_le_sqrt (by nlinarith only [hT, hγ])
  have hsqT : Real.sqrt γ * Real.sqrt T = u := by
    rw [hu, ← Real.sqrt_mul hγ.le, mul_comm]
  -- the comparators
  obtain ⟨hinv, hratio, -⟩ := hr γ M hM hγr' j r hj
  have hσ : ∀ k : ℤ, 0 < sigmaBar M k := fun k ↦ (Annealed.sigmaBar M k).2
  have hΘ := (hs M hM.2.1 (hM.1 ▸ hγs') (j - 2) r (by lia)).2.2.2
  rw [hM.1] at hΘ
  have hratio_bd : |sigmaBar M r / sigmaBar M (j - 2) - 1| ≤ 2154 * Cs * a * F ^ 2 := by
    have hcast : (r : ℝ) - ((j - 2 : ℤ) : ℝ) = g + 2 := by rw [hgdef]; push_cast; ring
    rw [hcast] at hΘ
    have hγa : γ ≤ a := by
      have : a * a = γ := Real.mul_self_sqrt hγ.le
      nlinarith only [this, ha0, ha1]
    have hlog := AnomalousScaling.LocalStability.modified_gamma_log_le hγ
      (hγ512.trans (by norm_num))
    have hpow0 : 0 ≤ (3 : ℝ) ^ (γ * (g + 2)) := Real.rpow_nonneg (by norm_num) _
    have hex := (qibackA_exponents hg hγ512 0 le_rfl).2
    calc |sigmaBar M r / sigmaBar M (j - 2) - 1|
        ≤ |(Annealed.sigmaBar M r : ℝ) / (Annealed.sigmaBar M (j - 2) : ℝ) - 1| +
          |(Annealed.sigmaBar M (j - 2) : ℝ) / (Annealed.sigmaBar M r : ℝ) - 1| :=
          le_add_of_nonneg_right (abs_nonneg _)
      _ ≤ Cs * γ * (g + 2 + |Real.log γ| ^ 2) * (3 : ℝ) ^ (γ * (g + 2)) := hΘ
      _ ≤ Cs * (a * (g + 18)) * (3 : ℝ) ^ (γ * (g + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ hpow0
          have : γ * (g + 2 + |Real.log γ| ^ 2) ≤ a * (g + 18) := by
            nlinarith only [hγa, hlog, hg, ha0]
          calc Cs * γ * (g + 2 + |Real.log γ| ^ 2) = Cs * (γ * (g + 2 + |Real.log γ| ^ 2)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith only [hCs])
      _ = Cs * a * ((g + 18) * (3 : ℝ) ^ (γ * (g + 2))) := by ring
      _ ≤ Cs * a * (2154 * F ^ 2) := by
          refine mul_le_mul_of_nonneg_left (by simpa only [hFdef] using hex)
            (mul_nonneg (by linarith only [hCs]) ha0)
      _ = _ := by ring
  set σ : ℝ := sigmaBar M (j - 2) with hσdef
  set σ' : ℝ := sigmaBar M r with hσ'def
  have hσ0 : 0 < σ := hσ _
  have hσ'0 : 0 < σ' := hσ _
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  -- the error `E`
  set E : ℝ := homogErrorS (1 / 256) 1 y j (coeffField M.nu (j - 2) ω) σ with hEdef
  have hEnn : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hF2 : F ^ 2 = (3 : ℝ) ^ (g / 256) := by
    rw [hFdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hEu : E ≤ F * u := by
    have h1 : E ≤ homogErrorS qibS 1 y j (fun z ↦ coeffField M.nu (j - 2) ω z) σ :=
      homogErrorS_antitone (by norm_num [qibS]) (by norm_num [qibS]) _ _ _ _ _
    have h2 := (pow_le_pow_left₀ hEnn h1 2).trans (hE ι hι j y hy hsub)
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
    calc E ^ 2 ≤ T * γ * (3 : ℝ) ^ (qibS * g) := h2
      _ ≤ T * γ * (3 : ℝ) ^ (g / 256) := by
          refine mul_le_mul_of_nonneg_left (rpow3_le ?_) (by positivity)
          norm_num [qibS]; linarith only [hg]
      _ = (F * u) ^ 2 := by rw [mul_pow, hF2, hu, Real.sq_sqrt (by positivity)]; ring
  -- the shells
  have hζ0 : ∀ k, 0 ≤ qibZetaBound T r k := fun k ↦ by unfold qibZetaBound; positivity
  set ζs : ℝ := Real.sqrt T * (3 : ℝ) ^ (qibS * (g + 1) / 2) with hζsdef
  have hζs0 : 0 ≤ ζs := by rw [hζsdef]; positivity
  have hζs : ∀ k : ℤ, j - 1 ≤ k → qibZetaBound T r k ≤ ζs := by
    intro k hk
    unfold qibZetaBound
    refine mul_le_mul_of_nonneg_left (rpow3_le ?_) (Real.sqrt_nonneg _)
    have hk' : ((j - 1 : ℤ) : ℝ) ≤ k := Int.cast_le.2 hk
    push_cast at hk'
    have : max ((r : ℝ) - k) 0 ≤ g + 1 := max_le (by rw [hgdef]; linarith only [hk']) (by linarith only [hg])
    have h3 : (0 : ℝ) ≤ qibS := by norm_num [qibS]
    linarith only [mul_le_mul_of_nonneg_left this h3]
  have hzs_eq : Cr * a * ζs = Cr * u * (3 : ℝ) ^ ((g + 1) / 2048) := by
    rw [hζsdef, ← hsqT]
    have : qibS * (g + 1) / 2 = (g + 1) / 2048 := by norm_num [qibS]; ring
    rw [this]; ring
  have hSkew := qibackA_K_size (γ := γ) (ζs := ζs) (σ := σ) (Cσ := Cr) hγ.le
    (hγ512.trans (by norm_num)) (by linarith only [hCr]) ω (y := y) (l' := j) (r := r) (m := m)
    hζs0 hζ0 hζs hsub hZ hσ0 hinv
  set B : ℝ := (skewSize σ j (cube y j) (countK ω j m)).toReal with hBdef
  have hexp3 := qibackA_exp3 hg
  have hBv : B ≤ K₀ * F * u := by
    have h1 : B ≤ 36 * (Cr * a * ζs) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hSkew
    rw [hzs_eq] at h1
    refine h1.trans ?_
    have hu0' := hu0
    calc 36 * (Cr * u * (3 : ℝ) ^ ((g + 1) / 2048)) ≤ 36 * (Cr * u * (3 * F)) := by
          gcongr
      _ = (108 * Cr) * F * u := by ring
      _ ≤ K₀ * F * u := by
          gcongr
          rw [hK₀]; nlinarith only [hCr, hCs, hsd]
  -- the constant skew matrix `H`
  set U : Set (Vec d) := cube 0 r with hUdef
  set Hm : Mat d := countH ω (cube y j) U j r m with hHdef
  have hHnorm := qibackA_H_size (γ := γ) (ζs := ζs) (σ := σ) (Cσ := Cr) hγ.le
    (hγ512.trans (by norm_num)) (by linarith only [hCr]) ω (y := y) (l' := j) (r := r) (m := m)
    hζs0 hζ0 hζs hj hrm hsub hZ hinv
  have hH' : σ⁻¹ * matrixOperatorNorm Hm ≤ 3 * (702 + 3 * Real.sqrt d) * Cr * F ^ 2 * u := by
    rw [← matrixNorm_eq_matrixOperatorNorm]
    refine hHnorm.trans ?_
    have hex := (qibackA_exponents hg hγ512 (3 * Real.sqrt d) (by positivity)).1
    calc Cr * Real.sqrt γ * ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - j)) * (((r : ℝ) - j) + 2 + 3 * Real.sqrt d)
        = (Cr * a * ζs) * (3 : ℝ) ^ (γ * g) * (g + 2 + 3 * Real.sqrt d) := rfl
      _ = Cr * u * (((3 : ℝ) ^ ((g + 1) / 2048) * (3 : ℝ) ^ (γ * g) * (g + 2 + 3 * Real.sqrt d))) := by
          rw [hzs_eq]; ring
      _ ≤ Cr * u * (3 * (702 + 3 * Real.sqrt d) * F ^ 2) :=
          mul_le_mul_of_nonneg_left (by simpa only [hFdef] using hex) (by positivity)
      _ = _ := by ring
  set D : ℝ := |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm Hm with hDdef
  have hD' : D ≤ K₀ * F ^ 2 * (u + a) := by
    have h1 := add_le_add hratio_bd hH'
    refine h1.trans ?_
    have hF2p : 0 ≤ F ^ 2 := sq_nonneg _
    have hc1 : 2154 * Cs ≤ K₀ := by rw [hK₀]; nlinarith only [hCr, hCs, hsd]
    have hc2 : 3 * (702 + 3 * Real.sqrt d) * Cr ≤ K₀ := by rw [hK₀]; nlinarith only [hCr, hCs, hsd]
    nlinarith only [mul_le_mul_of_nonneg_right hc1 (mul_nonneg ha0 hF2p),
      mul_le_mul_of_nonneg_right hc2 (mul_nonneg hu0 hF2p)]
  -- the perturbation
  have hshift : qibTilde M.nu ω m r = fun z ↦ coeffField M.nu (j - 2) ω z +
      (countK ω j m z - volumeAverageMat (cube y j) (countK ω j m)) + Hm :=
    funext (coeffField_sub_average_eq hω M.nu (l' := j) (l := r) (m := m) (by lia) hrm
      (0 : Vec d) y r j)
  have hk : IsSkewW2Infty (rotCube 1 y j) (countK ω j m) := by
    rw [compare_rotCube_one]
    exact isSkewW2Infty_countK ω j m y j
  have hb := hp hR
    (coeffField_isUniformlyElliptic M.nu_pos (j - 2) ω (rotCube_isDomain hR y j).2.1) hk hσ0
  set b₀ : CoeffField d := fun z ↦ coeffField M.nu (j - 2) ω z +
    (countK ω j m z - volumeAverageMat (cube y j) (countK ω j m)) with hb₀def
  have hb₀ : IsUniformlyElliptic (rotCube 1 y j) b₀ := by
    simpa only [compare_rotCube_one] using hb.1
  have hjb : Real.sqrt (coarseJ (rotCube 1 y j) b₀ σ) ≤ Cp * (1 + E + B) ^ 2 * (E + B) := by
    simpa only [compare_rotCube_one] using hb.2
  have hconst := coarseJ_sqrt_add_constant_skew hR hb₀ (matTranspose_countH ω (cube y j) U j r m)
    hσ0 hσ'0
  change Real.sqrt (coarseJ (rotCube 1 y j) (fun z ↦ b₀ z + Hm) σ') ≤ _ at hconst
  rw [show (fun z ↦ b₀ z + Hm) = qibTilde M.nu ω m r from hshift.symm] at hconst
  have hfactor : Real.sqrt σ / Real.sqrt σ' ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hσ'0)]
    have hs' := (le_div_iff₀ hσ0).1 hratio
    calc _ ≤ Real.sqrt (4 * σ') := Real.sqrt_le_sqrt (by linarith only [hs', hσ'0.le])
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  have hJ : 0 ≤ coarseJ (rotCube 1 y j) b₀ σ := coarseJ_nonneg ..
  have hJ' : 0 ≤ coarseJ (rotCube 1 y j) (qibTilde M.nu ω m r) σ' := coarseJ_nonneg ..
  have hD0 : 0 ≤ D := add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hσ0.le)
    (matrixOperatorNorm_nonneg _))
  have hconst' := hconst.trans (mul_le_mul_of_nonneg_right hfactor
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD0 (Real.sqrt_nonneg _))))
  have hsh : Real.sqrt (coarseJ (rotCube 1 y j) (qibTilde M.nu ω m r) σ') ≤
      2 * (Real.sqrt (coarseJ (rotCube 1 y j) b₀ σ) +
        D * Real.sqrt (1 + coarseJ (rotCube 1 y j) b₀ σ)) := hconst'
  have h := count_combine_perturbations (C := Cp) (K := K₀) (F := F) (u := u) (v := u) (a := a)
    (E := E) (B := B) (J := coarseJ (rotCube 1 y j) b₀ σ) (D := D)
    (J' := coarseJ (rotCube 1 y j) (qibTilde M.nu ω m r) σ') hCp hK₁ hF hu0 hu0 ha0 hu1 hu1 ha1
    hEnn ENNReal.toReal_nonneg hJ hD0 hJ' hEu hBv hjb hD' hsh
  rw [compare_rotCube_one] at h
  refine h.trans ?_
  have hsu : u ^ 2 = T * γ := Real.sq_sqrt (by positivity)
  have hsa : a ^ 2 = γ := Real.sq_sqrt hγ.le
  have hF12 : F ^ 12 = (3 : ℝ) ^ (3 / 128 * g) := by
    rw [hFdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hC₀' : 3 * (2 * ((1 + 2 * K₀) * (Cp * (2 + K₀) ^ 2 * K₀) + K₀)) ^ 2 = C₀ := rfl
  rw [hC₀', hsu, hsa, hF12]
  have hp3 : 0 ≤ γ * (3 : ℝ) ^ (3 / 128 * g) := by positivity
  have hm := le_max_right 1 (C₀ * (2 * T + 1))
  calc C₀ * (T * γ + T * γ + γ) * (3 : ℝ) ^ (3 / 128 * g)
      = (C₀ * (2 * T + 1)) * (γ * (3 : ℝ) ^ (3 / 128 * g)) := by ring
    _ ≤ max 1 (C₀ * (2 * T + 1)) * (γ * (3 : ℝ) ^ (3 / 128 * g)) :=
        mul_le_mul_of_nonneg_right hm hp3
    _ = _ := by ring

end QuenchedIntermittency.Separation
