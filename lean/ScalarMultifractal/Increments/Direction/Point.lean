module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.Increments.Direction.Law
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeMean
import QuenchedIntermittency.Window.Lower.Main.Budget
import QuenchedIntermittency.Window.Lower.Main.Depth
import QuenchedIntermittency.Window.Lower.Main.Empirical
import QuenchedIntermittency.Window.Lower.Main.Events
import QuenchedIntermittency.Window.Lower.Main.Exceptions
import QuenchedIntermittency.Window.Lower.Main.Maximal
import QuenchedIntermittency.Window.Lower.Main.Moments
import QuenchedIntermittency.Window.Lower.Main.Tails
import ScalarMultifractal.Increments.Direction.Local
import ScalarMultifractal.Increments.Direction.Scale
import ScalarMultifractal.Increments.Direction.Setup

/-! # The lower bound in one window at one slope

`sections/11-increments.tex:44-56` (Steps 1–3 of the proof of Proposition 11.2 and the change of scale in Step 4): for
one unit slope `ζ` with `|f · ζ| ≥ θ/2`, off an event of small probability, the average of `|e · 𝔹 ζ|^p` over the
cells of the inner cube is at least `(2 c_dir)^p 𝓢_p`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency QuenchedIntermittency.Window
open scoped ENNReal

namespace ScalarMultifractal

variable {d : ℕ}

private theorem min_one_le_rpow {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hs1 : s ≤ 1) : min 1 x ≤ x ^ s := by
  rcases le_total x 1 with h | h
  · exact (min_le_right _ _).trans
      ((Real.rpow_one x).ge.trans (Real.rpow_le_rpow_of_exponent_ge hx h hs1))
  · exact (min_le_left _ _).trans (Real.one_le_rpow h hs)

private theorem mul_le_one_real {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hy1

private theorem sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : √(x ^ p) = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, mul_one_div]

/-- The numerical form of the second moment method: `B = C^p T²` and `a ≥ q^p T`. -/
private theorem chebyshev_ratio_le {C q p T a N : ℝ} (hC : 0 < C) (hq : 0 < q) (hT : 0 < T) (hN : 0 < N)
    (ha : q ^ p * T ≤ a) : 4 * (C ^ p * T ^ 2) / (N * a ^ 2) ≤ 4 * (C * q⁻¹ ^ 2) ^ p / N := by
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hinv : (C * q⁻¹ ^ 2) ^ p = C ^ p * ((q ^ p) ^ 2)⁻¹ := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      ← Real.rpow_neg hq.le, ← Real.rpow_mul (by positivity), Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
    ring_nf
  calc _ ≤ 4 * (C ^ p * T ^ 2) / (N * (q ^ p * T) ^ 2) := by gcongr
    _ = _ := by rw [hinv]; field_simp

private theorem discard_ratio_le {C q p T a b : ℝ} (hC : 0 < C) (hq : 0 < q) (hT : 0 < T)
    (ha : q ^ p * T ≤ a) :
    4 * √(C ^ p * T ^ 2) * √b / a ≤ 4 * (C * q⁻¹ ^ 2) ^ (p / 2) * √b := by
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have ha0 : 0 < a := (mul_pos hqp hT).trans_le ha
  have hinv : (C * q⁻¹ ^ 2) ^ (p / 2) * q ^ p = C ^ (p / 2) := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast q⁻¹, ← Real.rpow_mul (by positivity),
      Real.inv_rpow hq.le, show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, mul_assoc,
      inv_mul_cancel₀ hqp.ne', mul_one]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le, sqrt_rpow hC.le, div_le_iff₀ ha0, ← hinv]
  calc _ = 4 * (C * q⁻¹ ^ 2) ^ (p / 2) * √b * (q ^ p * T) := by ring
    _ ≤ _ := by gcongr

/-- **The lower bound at one slope.** -/
theorem exists_window_lower_bound_point (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∃ K6 cdir : ℝ, 10 ≤ K6 ∧ 0 < cdir ∧ cdir ≤ 1 ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / blockLength κ γ →
    ∀ L : ℤ, n + max 2 ⌈K6 * p / blockLength κ γ⌉ * blockLength κ γ ≤ L → ∀ hl : n + 2 ≤ L + 2,
    ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 →
    structureFn M e' p (L + 2) n hl ≠ ⊤ ∧
    ∃ f : Vec d, vecNorm f = 1 ∧ ∀ ζ : Vec d, vecNorm ζ = 1 → θ / 2 ≤ |vecDot f ζ| →
      M.P.toMeasure {ω | ¬ ENNReal.ofReal ((2 * cdir) ^ p) * structureFn M e' p (L + 2) n hl ≤
        ENNReal.ofReal (dirCellMoment M.nu_pos (L + 2) 0 n p (cellIndex d n L) e ζ ω)} ≤
        ENNReal.ofReal (4 * η) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  obtain ⟨C₅, c₅, hC₅, hc₅, hc₅1, Hmom⟩ := qiwinlowB_local_moments d hd cstar hcstar κ hκ
  obtain ⟨Cδ, c₄, C₄, hCδ, hc₄, -, hC₄, Hmax⟩ := qiwinlowB_maximal_sum d hd cstar hcstar κ hκ
  obtain ⟨cs, hcs, -, Hscale⟩ := exists_window_scale_jump d hd cstar hcstar κ hκ
  obtain ⟨t, C, ht, hC, Hlocal⟩ := exists_dir_local_comparison hd hcstar.1 (zero_lt_one.trans_le hCδ)
  refine ⟨min c₅ (min c₄ cs), lt_min hc₅ (lt_min hc₄ hcs), fun θ hθ hθ4 ↦ ?_⟩
  -- the constants which depend on `θ`
  let q : ℝ := (d : ℝ)⁻¹ * (θ / 2)
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 := mul_le_one_real (inv_le_one_of_one_le₀ hd1) (by positivity) (by linarith only [hθ4])
  let D : ℝ := C₅ * q⁻¹ ^ 2
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC₅ (one_le_pow₀ ((one_le_inv₀ hq).2 hq1))
  let K6 : ℝ := max 10 (2 / (d : ℝ) * Real.logb 3 (100 * d * D))
  have hK6 : 10 ≤ K6 := le_max_left _ _
  obtain ⟨J, hJ, γs, hγs, Hscale⟩ := Hscale K6
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  let ρ : ℝ := 4 / 5 * qiwinlowA_density d
  have hρ : 0 < ρ := mul_pos (by norm_num) (qiwinlowA_density_pos d)
  let r : ℝ := min 1 ρ
  have hr : 0 < r := lt_min one_pos hρ
  let b : ℝ := q / 8
  have hb : 0 < b := by positivity
  refine ⟨K6, r * b * J⁻¹ / 2, hK6, by positivity, ?_, fun η hη hη1 ↦ ?_⟩
  · have h : r * b * J⁻¹ ≤ 1 := mul_le_one_real (mul_le_one_real (min_le_left _ _) hb.le
      (by dsimp only [b]; linarith only [hq1])) (by positivity) (inv_le_one_of_one_le₀ hJ)
    linarith only [h]
  -- the tolerance and the smallness of `γ`
  let ε : ℝ := min t (b / (C * (d / η * C₄)))
  have hε : 0 < ε := lt_min ht (by positivity)
  have hεb : C * ε * (d / η * C₄) ≤ b := by
    have h := (le_div_iff₀ (show 0 < C * (d / η * C₄) by positivity)).1 (min_le_right t (b / (C * (d / η * C₄))))
    exact (by ring : C * ε * (d / η * C₄) = ε * (C * (d / η * C₄))).trans_le h
  obtain ⟨ε₀, δcnt, CX, γL, HL, hε₀, hδcnt, hCX, hγL, Hlocal⟩ := Hlocal ε hε (min_le_left _ _)
  obtain ⟨ct, Jt, γt, hct, hJt, hγt, Htail⟩ :=
    qiwinlowB_localGood_tail d hd hcstar hκ (C₆ := K6) (by linarith only [hK6]) hε hε₀ hδcnt hCX
  obtain ⟨γE, hγE, Herr⟩ := qiwinlowB_error_tail d hcstar.1 hε
  obtain ⟨HD, Hdiscard⟩ := qiwinlowB_discard_budget hD hJt hct hη
  obtain ⟨γH, hγH, Hparam⟩ := exists_window_threshold hd hκ.1 (max HL HD) hη
  obtain ⟨γ₅, hγ₅, -, Hmom⟩ := Hmom 1 zero_le_one
  obtain ⟨γ₄, hγ₄, -, Hmax⟩ := Hmax 1 zero_le_one
  refine ⟨min (min γ₅ γ₄) (min (min γs γL) (min γt (min γE γH))), lt_min (lt_min hγ₅ hγ₄)
    (lt_min (lt_min hγs hγL) (lt_min hγt (lt_min hγE hγH))), ?_⟩
  intro γ hγ hsmall M hM hR p hp hpc n hmol L hL hl e e' he he'
  simp only [le_min_iff] at hsmall
  obtain ⟨⟨hγ₅', hγ₄'⟩, ⟨hγs', hγL'⟩, hγt', hγE', hγH'⟩ := hsmall
  obtain ⟨hh, hh0, hexp, hcardη, hgeo⟩ := Hparam γ hγ hγH'
  have hp0 : 0 < p := by linarith only [hp]
  have hhR : (0 : ℝ) < blockLength κ γ := by exact_mod_cast hh0
  have hpow : 0 ≤ (γ * blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hp₅ := hpc.trans (mul_le_mul_of_nonneg_right (min_le_left c₅ (min c₄ cs)) hpow)
  have hp₄ := hpc.trans (mul_le_mul_of_nonneg_right ((min_le_right c₅ _).trans (min_le_left c₄ cs)) hpow)
  have hps := hpc.trans (mul_le_mul_of_nonneg_right ((min_le_right c₅ _).trans (min_le_right c₄ cs)) hpow)
  have hhnat : ((blockLength κ γ).toNat : ℝ) = blockLength κ γ := by
    exact_mod_cast Int.toNat_of_nonneg hh0.le
  let K : ℤ := max 2 ⌈K6 * p / (blockLength κ γ : ℝ)⌉
  obtain ⟨hk, hbig⟩ := hgeo L K (le_max_left _ _)
  obtain ⟨k, hkdef⟩ : ∃ k, k = L - K * blockLength κ γ := ⟨_, rfl⟩
  have hdepth := qiwinlowB_depth_card hd hD hp hh0 L 0 (0 : Fin d → ℤ) hk hbig
  change 4 * ((d : ℝ) * D) ^ p / ((qiwinlowA_points L (L - K * blockLength κ γ) 0 0).ncard : ℝ) ≤ _ at hdepth
  have hgap : L + 2 = k + 2 + K * blockLength κ γ := by rw [hkdef]; ring
  rw [← hkdef] at hk hbig hdepth
  have hn : n ≤ k := by
    rw [hkdef]
    exact le_sub_iff_add_le.2 hL
  have hs := Hscale γ hγ hγs' M hM hR p hp hps n hmol e' he' (L + 2) (k + 2) (by omega) hl hgap
  have htail (V : Window d) (hV : V.rot = 1) (hVs : V.scale = k + 2) :=
    Htail γ hγ hγt' M hM hR hc₅ hc₅1 hp hp₅ (L + 2) V hV (hVs.trans (eq_sub_of_add_eq hgap.symm))
  -- the localization points and the first moments
  let V := qiwinlowA_points L k (0 : Fin d → ℤ) 0
  have hVfin : V.Finite := qiwinlowA_points_finite hk 0 0
  let : Fintype V := hVfin.fintype
  have hVpos : (0 : ℝ) < V.ncard :=
    (mul_pos (qiwinlowA_density_pos d) (by positivity)).trans_le (qiwinlowA_points_card hd hk hbig 0 0)
  let : Nonempty V := Set.nonempty_coe_sort.2 ((Set.ncard_pos hVfin).1 (by exact_mod_cast hVpos))
  have hcard : (Fintype.card V : ℝ) = V.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let T := structureFn M e' p (k + 2) n (by omega)
  have hT : 0 < T.toReal := (Hmom γ hγ hγ₅' M hM hR p hp hp₅ n hmol k hn e' e' he' he').1
  have hTtop : T ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hT).2.ne
  refine ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTtop) hs, ?_⟩
  obtain ⟨f, hf, Hslope⟩ := exists_slope_dirCellMoment hd hcstar M hM hR (by omega : n + 2 ≤ k + 2) hp he he' hT
  refine ⟨f, hf, fun ζ hζ hfζ ↦ ?_⟩
  obtain ⟨-, -, hmoment, -⟩ := Hmom γ hγ hγ₅' M hM hR p hp hp₅ n hmol k hn e' ζ he' hζ
  let a := ∫ ω, dirCellMoment M.nu_pos (k + 2) 0 n p (cellIndex d n k) e ζ ω ∂M.P.toMeasure
  have hmean : q ^ p * T.toReal ≤ a := Hslope ζ (by positivity) hfζ
  have ha : 0 < a := (mul_pos (Real.rpow_pos_of_pos hq p) hT).trans_le hmean
  let Z (j : V) := dirCellMoment M.nu_pos (k + 2) (latticePt k j.1) n p (lowCellsOf n k j.1) e ζ
  have hZ0 (j : V) (ω) : 0 ≤ Z j ω := dirCellMoment_nonneg _ _ _ _ _ _ _ _ _
  have hZ (j : V) := dirCellMoment_moments hd hcstar M hM hR hn j.1 hp0.le he ζ (hmoment j.1).1 (hmoment j.1).2.2
  have hind : Pairwise fun i j ↦ IndepFun (Z i) (Z j) M.P.toMeasure := fun i j hij ↦
    (iIndepFun_dirCellMoment M hM hn 0 0 p e ζ).indepFun hij
  let W (j : V) := lowWindow (k + 5) j.1
  have hW (j : V) : (W j).scale = k + 2 := by change k + 5 - 3 = k + 2; omega
  let G (j : V) := qiwinlowB_localGood M γ ε ε₀ δcnt CX (blockLength κ γ).toNat (L + 2) (W j)
  let F (j : V) ω := ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (L + 2) (W j) ω
  -- the four exceptional events
  have h₁ := (Herr γ hγ hγE' M hM hR (latticePt L 0) (L + 2)).trans (ENNReal.ofReal_le_ofReal hexp)
  have h₂ : M.P.toMeasure {ω | (∑ j, Z j ω) / Fintype.card V < a / 2} ≤ ENNReal.ofReal η := by
    refine (qiwinlowB_prob_average_lt_half ha (fun j ↦ (hZ j).1) (fun j ↦ (hZ j).2.1) (fun j ↦ (hZ j).2.2)
      hind).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hcard]
    refine (chebyshev_ratio_le (by positivity) hq hT hVpos hmean).trans (le_trans ?_ (hdepth.trans hcardη))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hd1) hp0.le) (by norm_num)) hVpos.le
  have h₃ : M.P.toMeasure {ω | a / 4 < (∑ j, ((G j)ᶜ).indicator (Z j) ω) / Fintype.card V} ≤
      ENNReal.ofReal η := by
    refine (qiwinlowB_prob_discarded_average_gt_quarter (fun j ↦ (G j)ᶜ) ha
      (show 0 ≤ C₅ ^ p * T.toReal ^ 2 by positivity) (by positivity) (fun j ↦ (hZ j).1) hZ0
      (fun j ↦ (hZ j).2.2) fun j ↦ htail (W j) rfl (hW j)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (discard_ratio_le (by positivity) hq hT hmean).trans
      (Hdiscard _ p ((le_max_right _ _).trans hh) hp)
  have h₄ := (Hmax γ hγ hγ₄' M hM hR p hp hp₄ n hmol e' he' (k + 2) (by omega) (L + 2) (by omega)).2 V W hW
    (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top
  refine (measure_mono ?_).trans (((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add h₁ h₂)) ((measure_union_le _ _).trans (add_le_add h₃ h₄)))).trans_eq ?_)
  swap
  · rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- the bound off the exceptional events
  intro ω hω
  by_contra hgood
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hgood
  obtain ⟨⟨g₁, g₂⟩, g₃, g₄⟩ := hgood
  refine hω ?_
  have hinv : 0 ≤ 1 / p := by positivity
  have hinv1 : 1 / p ≤ 1 := (div_le_one hp0).2 (by linarith only [hp])
  have h0 : latticePt L (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  let A (j : V) := dirCellMoment M.nu_pos (L + 2) (latticePt L 0) n p (lowCellsOf n k j.1) e ζ ω
  have hgeom := mul_le_mul_of_nonneg_left (OrderLocalWindow.average_points_le hd hn hk hbig 0
    (fun y ↦ |vecDot e (matVecMul (cubeMatrix M.nu_pos (L + 2) 0 (cube (latticePt n y) n) ω) ζ)| ^ p)
    fun _ ↦ by positivity) (show 0 ≤ 4 / 5 * qiwinlowA_density d by positivity)
  have hcancel : 4 / 5 * qiwinlowA_density d * (5 / 4 * (qiwinlowA_density d)⁻¹) = 1 := by
    have := (qiwinlowA_density_pos d).ne'
    field_simp
  rw [← mul_assoc, hcancel, one_mul] at hgeom
  have hroot : 2 * b ≤ (q ^ p / 4) ^ (1 / p) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 4⁻¹ by norm_num) (by norm_num) hinv1
    rw [Real.rpow_one] at h
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul hq.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact (show 2 * b = q * 4⁻¹ by dsimp only [b]; ring).trans_le (mul_le_mul_of_nonneg_left h hq.le)
  have herr : C * ε * ((d / η) * C₄ ^ p) ^ (1 / p) ≤ b := by
    have hk1 : 1 ≤ (d : ℝ) / η := (one_le_div hη).2 (hη1.trans hd1)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    refine le_trans ?_ hεb
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hk1 hinv1).trans_eq (Real.rpow_one _)
  have key := qiwinlowB_empirical_readout_of_jump hd1 (by linarith only [hp] : 1 ≤ p) hρ hr.le hb.le hJ0
    (Real.rpow_nonneg hq.le p) hC₄ (by positivity : 0 ≤ C * ε) hη hTtop (min_one_le_rpow hρ hinv hinv1) hroot
    herr hs {j | ω ∈ G j} (fun j ↦ Z j ω) A (fun j ↦ F j ω) (fun j ↦ hZ0 j ω)
    (fun _ ↦ dirCellMoment_nonneg _ _ _ _ _ _ _ _ _) hmean g₂
    (by
      convert g₃ using 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : ω ∈ G j <;> simp [hj, Set.indicator])
    (by rw [ENNReal.ofReal_mul hd0.le, ENNReal.ofReal_natCast]; exact g₄)
    (by simpa only [A, dirCellMoment, h0] using hgeom)
    fun j hj hF ↦ Hlocal M hM hγ hγL' (hhnat.symm ▸ (le_max_left _ _).trans hh) hn hk j.2 ω
      (by linarith only [hp]) e ζ he hζ g₁ hj hF
  rwa [show 2 * (r * b * J⁻¹ / 2) = r * b * J⁻¹ by ring]

end ScalarMultifractal
