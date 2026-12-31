module

public import AnomalousScaling.Exports.LagrangianP2
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.exitThreshold
import AnomalousScaling.Exports.LagrangianP2Exit
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.Dipole.Representer
import LagrangianIntermittency.ABK5.Translation.QEvent
import LagrangianIntermittency.Exit.GoodCube.Exit
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Process.Negate.Sample
import SpontaneousStochasticity.Goodexit.CellChain
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-!
# Crossings of good cubes and the exit bound (07:105–126)

Clause (b) of Proposition 4.5 (`e.exit`). The crossing property (`e.diff.percolation`) of the scale
`Y_i` at the samples `±τ_z ω` is read as a property of the good cubes `Q(z + 3^{l-1} y + □_l, ε₀)`,
`y ∈ ℤ^d`. Step 1 chooses the least scale `l` with `t ≤ η 3^{i-l} τ_l`; SpontaneousStochasticity's
`exit_laplace_from_crossing` chains the one-cube bound of Lemma 10.3 along the crossings (Steps 2
and 3), and the exponential Chebyshev inequality gives the exit bound.

Compared with the paper, the constants come from the number `q < 1` of
`ljgood_exit_from_good_cube` and from the overlap bound `5^d` of the chaining lemma.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Process.ContinuousPath (discountedStoppingWeight)
open Algsuperdiff.Section3.Provider.Percolation (IsLatticePath cubeAt)
open Algsuperdiff.Section5.Percolation (Site IsPathFrom pathSites)
open Algsuperdiff.Section5.Trace (closedPartitionCube openEnlargedPartitionCube rescaleSite)
open Homogenization MeasureTheory MarkovProcess AnomalousScaling SpontaneousStochasticity Set
open DivergenceFormProcess.Form
open scoped ENNReal NNReal Pointwise

namespace LagrangianIntermittency.Exit

variable {d : ℕ}

/-- The exit bound for one sample `ω` whose translate `τ_z ω` has the crossing property below the
scale `i - Y`. The inputs on the model are the almost-monotonicity of `σ̄` (AZ (5.2)) and the
one-cube bound `e.diff.cube` at rate `ρ`. -/
private theorem ljcross_sample (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    {Creg CA ε₀ ρ : ℝ} (hρ : 2⁻¹ ≤ ρ) (hρ1 : ρ < 1)
    (hσ : ∀ a b : ℤ, a ≤ b → sigmaBar M a ≤ 2 * sigmaBar M b ∧
      sigmaBar M b ≤ 2 * (3 : ℝ) ^ (γ * ((b : ℝ) - a)) * sigmaBar M a)
    (ω : Cutoff.CutoffSample d) (hω : ω.1 ∈ OmegaReg d γ) (m n i : ℤ) (hnm : n ≤ m) (z : Vec d)
    (hone : ∀ l : ℤ, l ≤ m → ∀ y : Vec d, ω ∈ qEvent M Creg CA l y ε₀ →
      ∀ x ∈ closure (cube y (l - 1)),
        ∫⁻ p, discountedStoppingWeight (diffusiveTime M l)⁻¹
            (ContinuousPath.exitTime (cube y l)) p
            ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure ≤ ENNReal.ofReal ρ)
    (Y : ℕ)
    (hcross : ∀ l : ℤ, l ≤ i - (Y : ℤ) → ∀ (N : ℕ) (x : ℕ → Fin d → ℤ),
      IsLatticePath x N → x 0 ∈ cubeAt (i - l).toNat 0 →
      x N ∉ cubeAt ((i - l).toNat + 1) 0 →
      (3 / 4 : ℝ) * (3 : ℝ) ^ (i - l).toNat ≤
        ((qSiteCount M Creg CA l ε₀ (pathSites N x)
          (Cutoff.translateCutoffSample z ω) : ℕ) : ℝ))
    (t : ℝ) (ht : 0 < t) (htn : t ≤ diffusiveTime M n) :
    let ce : ℝ := -Real.log ρ / (4 * (5 : ℝ) ^ d)
    192 / (ce / 2) ^ 2 * (3 : ℝ) ^ Y * t ≤ (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n →
    ∀ x ∈ closure (cube z (i - 1)),
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure
          {p | ContinuousPath.exitTime (cube z i) p ≤ ENNReal.ofReal t} ≤
        ENNReal.ofReal (Real.exp
          (-(ce ^ 2 / 48 * ((3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t)))) := by
  intro ce hbig x hx
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  have hce : 0 < ce := div_pos (neg_pos.2 (Real.log_neg hρ0 hρ1)) (by positivity)
  have hce1 : ce ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos hρ0
    have h2 : ρ⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos hρ
    have h3 : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
    linarith
  set η : ℝ := ce / 2 with hηdef
  have hη : 0 < η := half_pos hce
  have hη1 : η ≤ 1 := by linarith
  have hτ (l : ℤ) : 0 < diffusiveTime M l :=
    div_pos (zpow_pos (by norm_num) _) (Annealed.sigmaBar M l).2
  have hσ0 (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have h9 (l : ℤ) : (3 : ℝ) ^ (2 * l) = ((3 : ℝ) ^ l) ^ 2 := by
    rw [mul_comm, zpow_mul]
    norm_cast
  set χ : ℝ := (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t with hχ
  have hχt : χ * t = ((3 : ℝ) ^ (i - n)) ^ 2 * diffusiveTime M n := by
    rw [hχ, div_mul_cancel₀ _ ht.ne', h9]
  -- Step 1: the least scale `l` with `t ≤ η 3^{i-l} τ_l`
  let P : ℤ → Prop := fun l => t ≤ η * (3 : ℝ) ^ (i - l) * diffusiveTime M l
  have hCt : 192 / η ^ 2 * (3 : ℝ) ^ Y * t ≤ χ * t := by
    rw [hχt, ← h9]
    exact hbig
  have hY1 : (1 : ℝ) ≤ 3 ^ Y := one_le_pow₀ (by norm_num)
  have hPn : P n := by
    have h1 : t ≤ η ^ 2 * (((3 : ℝ) ^ (i - n)) ^ 2 * diffusiveTime M n) := by
      have h2 : (η ^ 2)⁻¹ * t ≤ 192 / η ^ 2 * (3 : ℝ) ^ Y * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht.le
        rw [div_eq_inv_mul, mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      have h3 := (h2.trans hCt).trans_eq hχt
      rwa [inv_mul_le_iff₀ (by positivity)] at h3
    refine (pow_le_pow_iff_left₀ ht.le (by have := hτ n; positivity) two_ne_zero).1 ?_
    calc t ^ 2 = t * t := sq t
      _ ≤ η ^ 2 * (((3 : ℝ) ^ (i - n)) ^ 2 * diffusiveTime M n) * diffusiveTime M n :=
        mul_le_mul h1 htn ht.le (by have := hτ n; positivity)
      _ = (η * (3 : ℝ) ^ (i - n) * diffusiveTime M n) ^ 2 := by ring
  -- `3^{i-l} τ_l → 0` as `l → -∞`, so the scales with `P` are bounded below
  have hbdd : ∃ b : ℤ, ∀ l : ℤ, P l → b ≤ l := by
    set K : ℝ := η * (2 * (3 : ℝ) ^ (i : ℝ) * (3 : ℝ) ^ (γ * (n : ℝ)) / sigmaBar M n) with hK
    have hK0 : 0 < K := by have := hσ0 n; positivity
    refine ⟨min n ⌊Real.logb 3 (t / K) / (1 - γ)⌋, fun l hl => ?_⟩
    rcases le_or_gt n l with h | h
    · exact (min_le_left _ _).trans h
    refine (min_le_right _ _).trans (Int.floor_le_iff.2 (lt_of_le_of_lt ?_ (lt_add_one _)))
    have h1 : η * (3 : ℝ) ^ (i - l) * diffusiveTime M l ≤ K * (3 : ℝ) ^ ((1 - γ) * l) := by
      have h2 : diffusiveTime M l ≤
          (3 : ℝ) ^ (2 * l) * (2 * (3 : ℝ) ^ (γ * ((n : ℝ) - l)) / sigmaBar M n) := by
        refine (div_eq_mul_inv _ _).trans_le (mul_le_mul_of_nonneg_left ?_
          (zpow_nonneg (by norm_num) _))
        change (sigmaBar M l)⁻¹ ≤ _
        rw [inv_eq_one_div, div_le_div_iff₀ (hσ0 l) (hσ0 n), one_mul]
        exact (hσ l n h.le).2
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hη.le
        (zpow_nonneg (by norm_num) _))).trans_eq ?_
      have h3 : (3 : ℝ) ^ (i - l) * (3 : ℝ) ^ (2 * l) * (3 : ℝ) ^ (γ * ((n : ℝ) - l)) =
          (3 : ℝ) ^ (i : ℝ) * (3 : ℝ) ^ (γ * (n : ℝ)) * (3 : ℝ) ^ ((1 - γ) * l) := by
        simp only [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1
        push_cast
        ring
      rw [hK]
      linear_combination (2 * η / sigmaBar M n) * h3
    have h4 : t / K ≤ (3 : ℝ) ^ ((1 - γ) * l) := by
      rw [div_le_iff₀' hK0]
      exact hl.trans h1
    rw [div_le_iff₀' (by linarith [hγ.2])]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (div_pos ht hK0)).2 h4
  obtain ⟨l, hPl, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨n, hPn⟩
  have hln : l ≤ n := hmin n hPn
  set a : ℝ := (3 : ℝ) ^ (i - l) with ha
  have ha0 : 0 < a := zpow_pos (by norm_num) _
  -- the two bounds on `a = 3^{i-l}`
  have hlo : χ * t ≤ 2 * (a ^ 2 * diffusiveTime M l) := by
    have h1 : ((3 : ℝ) ^ l) ^ 2 * (sigmaBar M n)⁻¹ ≤ 2 * diffusiveTime M l := by
      change _ ≤ 2 * ((3 : ℝ) ^ (2 * l) / sigmaBar M l)
      rw [h9, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (hσ0 n) (hσ0 l)]
      refine (mul_le_mul_of_nonneg_left (hσ l n hln).1 (sq_nonneg _)).trans_eq ?_
      ring
    have h2 : (3 : ℝ) ^ (i - n) * (3 : ℝ) ^ n = a * (3 : ℝ) ^ l := by
      rw [ha, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), sub_add_cancel,
        sub_add_cancel]
    calc χ * t = ((3 : ℝ) ^ (i - n) * (3 : ℝ) ^ n) ^ 2 * (sigmaBar M n)⁻¹ := by
          rw [hχt, diffusiveTime, h9]
          ring
      _ = a ^ 2 * (((3 : ℝ) ^ l) ^ 2 * (sigmaBar M n)⁻¹) := by rw [h2]; ring
      _ ≤ a ^ 2 * (2 * diffusiveTime M l) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 2 * (a ^ 2 * diffusiveTime M l) := by ring
  have hup : η * a * diffusiveTime M l < 6 * t := by
    have h1 : ¬P (l - 1) := fun h => by
      have := hmin _ h
      omega
    have h2 : diffusiveTime M l ≤ 18 * diffusiveTime M (l - 1) := by
      change (3 : ℝ) ^ (2 * l) / sigmaBar M l ≤
        18 * ((3 : ℝ) ^ (2 * (l - 1)) / sigmaBar M (l - 1))
      rw [h9, h9, zpow_sub_one₀ (by norm_num), mul_div_assoc',
        div_le_div_iff₀ (hσ0 l) (hσ0 (l - 1))]
      refine (mul_le_mul_of_nonneg_left (hσ (l - 1) l (by omega)).1 (sq_nonneg _)).trans_eq ?_
      ring
    have h3 : (3 : ℝ) ^ (i - (l - 1)) = a * 3 := by
      rw [ha, show i - (l - 1) = i - l + 1 by ring, zpow_add_one₀ (by norm_num)]
    simp only [P, h3, not_le] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hη.le ha0.le)
    linarith
  have haχ : η / 12 * χ < a := by
    have h1 := mul_le_mul_of_nonneg_left hlo hη.le
    have h2 := mul_lt_mul_of_pos_left hup (mul_pos two_pos ha0)
    refine lt_of_mul_lt_mul_right ?_ ht.le
    linear_combination h1 / 12 + h2 / 12
  have ha16 : 16 * (3 : ℝ) ^ Y ≤ a := by
    have h1 : 192 / η ^ 2 * (3 : ℝ) ^ Y ≤ χ := le_of_mul_le_mul_right hCt ht
    have h2 : 16 * (3 : ℝ) ^ Y ≤ η / 12 * (192 / η ^ 2 * (3 : ℝ) ^ Y) := by
      have h3 : η / 12 * (192 / η ^ 2 * (3 : ℝ) ^ Y) = 16 * (3 : ℝ) ^ Y / η := by
        field_simp
        ring
      rw [h3, le_div_iff₀ hη]
      exact mul_le_of_le_one_right (by positivity) hη1
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans haχ.le)
  have hYl : (Y : ℤ) ≤ i - l := by
    refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 ?_
    rw [zpow_natCast]
    exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans ha16
  -- Steps 2 and 3: chain the one-cube bound over the cells `z + 3^{l-1} y`
  set k : ℕ := (i - l).toNat with hk
  have hki : (k : ℤ) = i - l := Int.toNat_of_nonneg (by omega)
  have hak : (3 : ℝ) ^ k = a := by rw [ha, ← hki, zpow_natCast]
  set c : ℝ := (3 : ℝ) ^ (l - 1) with hcdef
  have hc : 0 < c := zpow_pos (by norm_num) _
  let e : Vec d ≃ₜ Vec d := (Homeomorph.smulOfNeZero c hc.ne').trans (Homeomorph.addLeft z)
  have he (s : Set (Vec d)) : e '' s = z +ᵥ c • s := by
    rw [← image_smul, ← image_vadd, image_image]
    rfl
  have heball (w : Vec d) (r : ℝ) : e '' Metric.ball w r = Metric.ball (z + c • w) (c * r) := by
    rw [he, smul_ball hc.ne', Metric.vadd_ball, Real.norm_of_nonneg hc.le, vadd_eq_add]
  have hecball (w : Vec d) (r : ℝ) :
      e '' Metric.closedBall w r = Metric.closedBall (z + c • w) (c * r) := by
    rw [he, smul_closedBall' hc.ne', Metric.vadd_closedBall, Real.norm_of_nonneg hc.le, vadd_eq_add]
  have hcl : (3 : ℝ) ^ l = c * 3 := by
    rw [hcdef, ← zpow_add_one₀ (by norm_num), sub_add_cancel]
  have hci : (3 : ℝ) ^ (i - 1) = c * a := by
    rw [hcdef, ha, ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have hy (y : Site d) : z + c • rescaleSite 0 y = z + rescaledLatticePoint l y := by
    have h : Real.rpow 3 ((l : ℝ) - 1) = c := by
      rw [hcdef, ← Real.rpow_intCast, Int.cast_sub, Int.cast_one]
      rfl
    unfold rescaleSite rescaledLatticePoint
    rw [h]
    simp only [zpow_zero, mul_one]
  have hball (w : Vec d) (j : ℤ) : cube w j = Metric.ball w ((3 : ℝ) ^ j / 2) :=
    TwoLevel.azDipole_cube_eq_ball w j
  have hclos (w : Vec d) (j : ℤ) :
      closure (cube w j) = Metric.closedBall w ((3 : ℝ) ^ j / 2) := by
    rw [hball, closure_ball _ (half_pos (zpow_pos (by norm_num) j)).ne']
  have hsmall (y : Site d) :
      e '' closedPartitionCube 0 y = closure (cube (z + rescaledLatticePoint l y) (l - 1)) := by
    rw [closedPartitionCube, hecball, hy, hclos, ← hcdef, zpow_zero, mul_one, mul_one_div]
  have hbig' (y : Site d) :
      e '' openEnlargedPartitionCube 0 y = cube (z + rescaledLatticePoint l y) l := by
    rw [openEnlargedPartitionCube, heball, hy, hball, hcl, zpow_zero, mul_one,
      mul_div_assoc]
  have hout : e '' Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2) = cube z i := by
    rw [heball, smul_zero, add_zero, hball, pow_succ, hak]
    congr 1
    rw [show i = i - 1 + 1 by ring, zpow_add_one₀ (by norm_num), hci]
    ring
  have hex : ‖e.symm x‖ ≤ (3 : ℝ) ^ k / 2 := by
    have hx' : e (e.symm x) ∈ e '' Metric.closedBall 0 (a / 2) := by
      rw [e.apply_symm_apply, hecball, smul_zero, add_zero, ← mul_div_assoc, ← hci, ← hclos]
      exact hx
    rw [e.injective.mem_set_image, mem_closedBall_zero_iff] at hx'
    rwa [hak]
  classical
  let Good : Site d → Prop := fun y =>
    ω ∈ qEvent M Creg CA l (z + rescaledLatticePoint l y) ε₀
  have hgood : ∀ Δ : List (Site d), IsPathFrom k Δ →
      (3 / 4 : ℝ) * 3 ^ k ≤ (Δ.toFinset.filter Good).card := by
    intro Δ hΔ
    obtain ⟨N, w, hw, hw0, hwN, hsites⟩ :=
      Algsuperdiff.Section5.Percolation.exists_isLatticePath_of_isPathFrom hΔ
    refine (hcross l (by omega) N w hw hw0 hwN).trans_eq ?_
    rw [qSiteCount_eq_card_filter, hsites]
    congr 2
    exact Finset.filter_congr fun y _ =>
      (ABK5.liabkloc_qEvent_translate M Creg CA l z _ ε₀ ω).symm
  have hL := ((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1).1 hω).1
  obtain ⟨S, hS⟩ := hL.1
  have hlap := SpontaneousStochasticity.Goodexit.exit_laplace_from_crossing hS e k
    (hak ▸ (le_mul_of_one_le_right (by norm_num) hY1).trans ha16) Good hgood
    (diffusiveTime M l)⁻¹ (inv_nonneg.2 (hτ l).le) (ENNReal.ofReal ρ) ENNReal.ofReal_ne_top
    (fun y hGy w hw => by
      rw [hsmall] at hw
      rw [hbig']
      exact hone l (hln.trans hnm) _ hGy w hw)
    x hex
  rw [hout, hak] at hlap
  have hpow : ENNReal.ofReal ρ ^ ⌈a / (4 * (5 : ℝ) ^ d)⌉₊ ≤
      ENNReal.ofReal (Real.exp (-(ce * a))) := by
    rw [← ENNReal.ofReal_pow hρ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (pow_pos hρ0 _), Real.log_pow, Real.exp_le_exp]
    refine (mul_le_mul_of_nonpos_right (Nat.le_ceil _)
      (Real.log_nonpos hρ0.le hρ1.le)).trans_eq ?_
    simp only [ce]
    ring
  have hopen : IsOpen (cube z i) := hball z i ▸ Metric.isOpen_ball
  have h := SpontaneousStochasticity.Goodexit.exit_probability_le_of_laplace _ (cube z i) hopen
    t.toNNReal (T := diffusiveTime M l) (ce := ce) (K := a) (delta := Real.sqrt (η / 12))
    (b := χ) (hτ l) hce
    (by
      rw [Real.coe_toNNReal t ht.le, div_le_iff₀ (hτ l)]
      exact hPl)
    (by
      rw [Real.sq_sqrt (by positivity)]
      exact haχ.le)
    (hlap.trans hpow)
  refine h.trans_eq ?_
  rw [Real.sq_sqrt (by positivity), hηdef]
  ring_nf

/-- **The exit bound `e.exit` of Proposition 4.5(b)** (07:105–126), from the crossing property of
the scale `Y_i = percolationScaleTotal M Creg CA i ε₀` (the last clause of
`liabk5_P45_ingredients`). `C_ex ≥ 1` and `c_ex ∈ (0, 1]` depend on `d` only, and `ε₀, γ₁` on
`d, c*, Creg, CA`. The conclusion is clause (b) of `exit_estimate`. -/
theorem ljcross_exit_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cex cex : ℝ, 1 ≤ Cex ∧ 0 < cex ∧ cex ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar → ∀ Creg CA : ℝ, 0 < Creg → 0 < CA →
    ∃ ε₀ γ₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, M.gamma = γ → Disorder.cstar M = cstar →
    ∀ m n i : ℤ, n ≤ m → ∀ z : Vec d,
      (∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ l : ℤ,
        l ≤ i - (percolationScaleTotal M Creg CA i ε₀ ω : ℤ) →
        ∀ (N : ℕ) (x : ℕ → Fin d → ℤ),
          IsLatticePath x N → x 0 ∈ cubeAt (i - l).toNat 0 →
          x N ∉ cubeAt ((i - l).toNat + 1) 0 →
          (3 / 4 : ℝ) * (3 : ℝ) ^ (i - l).toNat ≤
            ((qSiteCount M Creg CA l ε₀ (pathSites N x) ω : ℕ) : ℝ)) →
      ∀ᵐ ω ∂M.P.toMeasure,
        ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
        ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
          Cex * exitThreshold M Creg CA ε₀ i z ω * t ≤
            (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n →
        ∀ x ∈ closure (cube z (i - 1)),
          (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
              {p | ContinuousPath.exitTime (cube z i) p ≤ ENNReal.ofReal t} ≤
            ENNReal.ofReal (Real.exp
              (-(cex * ((3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t)))) := by
  obtain ⟨q, hq, hgood⟩ := ljgood_exit_from_good_cube d hd
  set ρ : ℝ := max q.toReal 2⁻¹ with hρdef
  have hρ : 2⁻¹ ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := by
    refine max_lt ?_ (by norm_num)
    exact (ENNReal.toReal_lt_toReal hq.ne_top ENNReal.one_ne_top).2 hq
  have hqρ : q ≤ ENNReal.ofReal ρ :=
    (ENNReal.ofReal_toReal hq.ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  set ce : ℝ := -Real.log ρ / (4 * (5 : ℝ) ^ d) with hcedef
  have hce : 0 < ce := div_pos (neg_pos.2 (Real.log_neg hρ0 hρ1)) (by positivity)
  have hce1 : ce ≤ 1 := by
    rw [hcedef, div_le_one (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos hρ0
    have h2 : ρ⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos hρ
    have h3 : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨192 / (ce / 2) ^ 2, ce ^ 2 / 48, ?_, by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith
  intro cstar hcstar Creg CA hCreg hCA
  obtain ⟨ε₀, g1, hε₀, hε₀4, hg1, hg132, hcube⟩ := hgood cstar hcstar Creg CA hCreg hCA
  obtain ⟨_, g2, _, hg2, hroot⟩ := AnomalousScaling.Root.sigmaBar_root_bounds d hcstar
  refine ⟨ε₀, min g1 g2, hε₀, hε₀4, lt_min hg1 hg2, (min_le_left _ _).trans hg132, ?_⟩
  intro γ hγ hγ₁ M hMγ hcs m n i hnm z hae
  have hσ (a b : ℤ) (hab : a ≤ b) : sigmaBar M a ≤ 2 * sigmaBar M b ∧
      sigmaBar M b ≤ 2 * (3 : ℝ) ^ (γ * ((b : ℝ) - a)) * sigmaBar M a := by
    obtain ⟨-, h1, h2, -⟩ := hroot M hcs (hMγ ▸ hγ₁.trans (min_le_right _ _)) a b hab
    rw [hMγ] at h2
    refine ⟨h1, ?_⟩
    change (Annealed.sigmaBar M b : ℝ) ≤ _ * (Annealed.sigmaBar M a : ℝ)
    linarith
  have hP : ShellLaw d γ cstar M.P := by
    subst hMγ
    exact ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, hcs⟩
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
      (Model.omegaReg_measure_eq_one M.P hP)
  have hT := Cutoff.measurable_translateCutoffSample (d := d) z
  have hNg := Cutoff.measurable_negateCutoffSample (d := d)
  have hplus := ae_of_ae_map (μ := (Cutoff.cutoffSampleLaw M).toMeasure) hT.aemeasurable
    (by rw [Cutoff.map_translateCutoffSample_cutoffSampleLaw]; exact hae)
  have hminus := ae_of_ae_map (μ := (Cutoff.cutoffSampleLaw M).toMeasure)
    (hNg.comp hT).aemeasurable (by
      rw [← Measure.map_map hNg hT, Cutoff.map_translateCutoffSample_cutoffSampleLaw,
        Cutoff.map_negateCutoffSample_cutoffSampleLaw]
      exact hae)
  have hreg' := ae_of_ae_map (μ := (Cutoff.cutoffSampleLaw M).toMeasure)
    (f := Subtype.val) measurable_subtype_coe.aemeasurable
    (by rwa [Cutoff.map_cutoffSampleLaw_val])
  rw [← Cutoff.map_cutoffSampleLaw_val M]
  refine (MeasurableEmbedding.subtype_coe
    (Cutoff.measurableSet_lowerTailGoodSet d)).ae_map_iff.2 ?_
  filter_upwards [hplus, hminus, hreg'] with ω h1 h2 hω ω' hω' t ht htn hbig x hx
  -- the bound at a sample `ω₁ = ±ω`
  have key (ω₁ : Cutoff.CutoffSample d) (hω₁ : ω₁.1 ∈ OmegaReg d γ) (Y : ℕ)
      (hY : (3 : ℝ) ^ Y ≤ exitThreshold M Creg CA ε₀ i z ω.1)
      (hc : ∀ l : ℤ, l ≤ i - (Y : ℤ) → ∀ (N : ℕ) (x : ℕ → Fin d → ℤ),
        IsLatticePath x N → x 0 ∈ cubeAt (i - l).toNat 0 →
        x N ∉ cubeAt ((i - l).toNat + 1) 0 →
        (3 / 4 : ℝ) * (3 : ℝ) ^ (i - l).toNat ≤
          ((qSiteCount M Creg CA l ε₀ (pathSites N x)
            (Cutoff.translateCutoffSample z ω₁) : ℕ) : ℝ)) :=
    ljcross_sample hd hγ M hρ hρ1 hσ ω₁ hω₁ m n i hnm z
      (fun l hl y hy w hw =>
        ((hcube γ hγ (hγ₁.trans (min_le_left _ _)) M hMγ hcs ω₁ hω₁ m l hl y hy).2.2 w
          hw).trans hqρ)
      Y hc t ht htn
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity))
        ht.le).trans hbig) x hx
  have hΞ : exitThreshold M Creg CA ε₀ i z ω.1 =
      (3 : ℝ) ^ max (percolationScaleTotal M Creg CA i ε₀ (Cutoff.translateCutoffSample z ω))
        (percolationScaleTotal M Creg CA i ε₀
          (Cutoff.negateCutoffSample (Cutoff.translateCutoffSample z ω))) := by
    unfold exitThreshold
    exact dite_eq_left ω.2
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  rcases hω' with rfl | rfl
  · refine key ω hω _ ?_ h1
    rw [hΞ]
    exact pow_le_pow_right₀ h3 (le_max_left _ _)
  · have hcomm : Cutoff.translateCutoffSample z (Cutoff.negateCutoffSample ω) =
        Cutoff.negateCutoffSample (Cutoff.translateCutoffSample z ω) :=
      Subtype.ext (funext fun _ => ShellField.ext fun _ => rfl)
    refine key (Cutoff.negateCutoffSample ω) (Process.ljnegs_mem_omegaReg hω)
      (percolationScaleTotal M Creg CA i ε₀
        (Cutoff.negateCutoffSample (Cutoff.translateCutoffSample z ω))) ?_ ?_
    · rw [hΞ]
      exact pow_le_pow_right₀ h3 (le_max_right _ _)
    · rw [hcomm]
      exact h2

end LagrangianIntermittency.Exit
