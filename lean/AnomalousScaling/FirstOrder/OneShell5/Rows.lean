module

public import AnomalousScaling.FirstOrder.OneShell5.Assembly
public import AnomalousScaling.FirstOrder.OneShell5.GridExpansion
public import AnomalousScaling.FirstOrder.OneShell12.Weights
import AnomalousScaling.FirstOrder.OneShell5.Samples
import AnomalousScaling.FirstOrder.OneShell5.GridData
import AnomalousScaling.FirstOrder.OneShell5.Independence
import AnomalousScaling.FirstOrder.OneShell5.CapExpansion
import AnomalousScaling.FirstOrder.OneShell5.Polynomial
import AnomalousScaling.FirstOrder.OneShell5.Rare
import AnomalousScaling.FirstOrder.OneShell5.Smallness
import AnomalousScaling.Weighted.Split.CountMoment

/-!
# The integrated one-shell estimates

The ordinary moment and the root-expansion norm of the remainder satisfy
the same estimate. The centred term retains the weight of Steps 3 and 4.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The good-event polynomial uses the square of (1+avarsigma)
and a single factor (varsigma+sqrtgamma). -/
abbrev OneShellGoodIndex := Expansion.PowerIndex (Unit ⊕ Fin 4) 1 × (Fin 4 ⊕ Unit)

/-- The exceptional term uses the cap and the threshold power. -/
abbrev OneShellRareIndex (N : ℕ) :=
  (Expansion.PowerIndex (Unit ⊕ Fin 4) 1 × (Unit ⊕ Unit)) × Expansion.PowerIndex (Fin 4) (N - 1)

private theorem os5_threshold_le {C ε h : ℝ} (hC : 3 ≤ C) (hε : 0 < ε)
    (j : ℕ) (hj : 0 < j) (hh : 1 ≤ h) (hle : 2 * (j : ℝ) / ε ≤ h) :
    h ^ (-C) ≤ (ε / (2 * j * h)) / Real.sqrt h := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hj0 : 0 < (j : ℝ) := Nat.cast_pos.2 hj
  refine (Real.rpow_le_rpow_of_exponent_le hh (neg_le_neg hC)).trans ?_
  have hsq : Real.sqrt h ≤ h := (Real.sqrt_le_left hh0.le).2
    (by rw [pow_two]; exact le_mul_of_one_le_left hh0.le hh)
  have he : 2 * (j : ℝ) ≤ ε * h := by simpa only [mul_comm h ε] using (div_le_iff₀ hε).1 hle
  rw [Real.rpow_neg hh0.le, Real.rpow_ofNat, ← one_div, div_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  simpa only [one_mul] using (calc
    2 * (j : ℝ) * h * Real.sqrt h ≤ 2 * (j : ℝ) * h * h :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 * (j : ℝ)) * h ^ 2 := by ring
    _ ≤ (ε * h) * h ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = ε * h ^ 3 := by ring)

private theorem os5_remainder_arithmetic {γ p h A X U : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hp : 1 ≤ p) (hh : 1 ≤ h) (hA : 0 ≤ A) (hX : 0 ≤ X) (hU : 0 ≤ U) :
    A * γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * (X * h ^ 2) *
        (U * h * Real.sqrt ((p + h) * γ)) + γ ^ 10 ≤
      (A * X * U + 1) * γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 8 * Real.sqrt ((p + h) * γ) := by
  have hγr : 0 ≤ γ ^ (1 / 2 - 1 / 128 : ℝ) := Real.rpow_nonneg hγ.le _
  have hg : Real.sqrt γ ≤ Real.sqrt ((p + h) * γ) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le (le_add_of_nonneg_right (by positivity : 0 ≤ h) |>.trans' hp))
  have htail : γ ^ 10 ≤ γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 8 * Real.sqrt ((p + h) * γ) := by
    calc
      _ ≤ γ ^ ((1 / 2 - 1 / 128) + 1 / 2 : ℝ) := by
        rw [← Real.rpow_ofNat]
        exact Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (by norm_num)
      _ = γ ^ (1 / 2 - 1 / 128 : ℝ) * Real.sqrt γ := by rw [Real.rpow_add hγ, Real.sqrt_eq_rpow]
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hγr (one_le_pow₀ hh)) hg (Real.sqrt_nonneg _) (by positivity)
  have hh78 : h ^ 7 ≤ h ^ 8 := pow_le_pow_right₀ hh (by decide)
  calc
    _ = (A * X * U * γ ^ (1 / 2 - 1 / 128 : ℝ)) *
      h ^ 7 * Real.sqrt ((p + h) * γ) + γ ^ 10 := by ring
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh78 (by positivity :
          0 ≤ A * X * U * γ ^ (1 / 2 - 1 / 128 : ℝ))) (Real.sqrt_nonneg ((p + h) * γ))) htail
      exact h.trans_eq (by ring)

private theorem os5_grid_norm {A : ℝ≥0∞} {cg γ h p C w B Mq : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hMq : 1 ≤ Mq)
    (hw : w ≤ Mq * (p + h)) (hB : B ≤ Mq * (p + h))
    (hOrder : Mq * (p + h) * γ * h ^ 2 ≤ cg)
    (hnorm : max w B ≤ cg / (γ * h ^ 2) →
      A ≤ ENNReal.ofReal (C * Real.sqrt (max p (max w B) * γ))) :
    A ≤ ENNReal.ofReal ((C * Real.sqrt Mq) * Real.sqrt ((p + h) * γ)) := by
  have hr := max_le hw hB
  have hpr : p ≤ Mq * (p + h) :=
    (le_add_of_nonneg_right hh.le).trans (le_mul_of_one_le_left (add_nonneg hp hh.le) hMq)
  have hc : max w B ≤ cg / (γ * h ^ 2) := (le_div_iff₀ (by positivity)).2
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans (by simpa only [mul_assoc] using hOrder))
  refine (hnorm hc).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.sqrt_mul (zero_le_one.trans hMq)]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
  exact (mul_le_mul_of_nonneg_right (max_le hpr hr) hγ.le).trans_eq (by ring)

private theorem os5_good_ofReal {A X a b Z : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z) :
    ENNReal.ofReal (A * X * (1 + a * Z) ^ 2 * (Z + b)) =
      ENNReal.ofReal A *
        (ENNReal.ofReal X * ((1 + ENNReal.ofReal a * ENNReal.ofReal Z) ^ 2 *
          (ENNReal.ofReal Z + ENNReal.ofReal b))) := by
  simp only [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (mul_nonneg hA hX),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA hX) (sq_nonneg _)),
    ENNReal.ofReal_pow (add_nonneg zero_le_one (mul_nonneg ha hZ)),
    ENNReal.ofReal_add zero_le_one (mul_nonneg ha hZ), ENNReal.ofReal_one,
    ENNReal.ofReal_add hZ hb]
  ac_rfl

/-- **(e.fo.reduction)**, with the size in AZ 13:427. The input constants
are ordered as in Appendix A. -/
theorem fo_oneShell_reduction_rows (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (j Nstar : ℕ) (hj : 2 ≤ j) (hNstar : j + 1 ≤ Nstar)
    {s s₀ cT ε₀ δcnt CX : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) (hst : s₀ ≤ s / 8)
    (hcT : cT ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (hδ : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) :
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
      ∀ (n L' L m : ℤ), m - L = h → L - L' = j * h →
        ∀ (hsc : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        ∀ (V : Window d), V.scale = L' → (V.rot : Mat d) = 1 →
        ∀ T : Finset ℤ, IsRoot h Nstar V L' T →
        ∀ k : ℤ, L' < k → k ≤ m →
        let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
        let μ := @Measure.prod _ _ (completedSigma M) inferInstance (completedLaw M) ν
        let mΩ := (completedSigma M).prod (inferInstance : MeasurableSpace (ShellField d))
        let copyNorm (f : (ℤ → ShellField d) × ShellField d → ℝ≥0∞) (ω : ℤ → ShellField d) :=
          (∫⁻ y, f (ω, y) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ)
        let cond (f : (ℤ → ShellField d) → ℝ≥0∞) :=
          @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) 4 f
        let ρ := ENNReal.ofReal (C * γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 8 * Real.sqrt ((p + h) * γ))
        ∃ (cent rem : (ℤ → ShellField d) × ShellField d → ℝ≥0∞)
          (Y : (ℤ → ShellField d) → ℝ≥0∞)
          (E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs
            (OneShellGoodIndex ⊕ OneShellRareIndex N) Y),
          @Measurable _ _ mΩ _ cent ∧ @Measurable _ _ mΩ _ rem ∧
          ((fun z ↦ ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hsc i z.1 -
            resampledSlope M hsc i k z.1 z.2))) ≤ᵐ[μ] fun z ↦ cent z + rem z) ∧
          (cond (copyNorm cent) ≤ᵐ[completedLaw M]
            fun _ ↦ ENNReal.ofReal (C * √γ * oneShellWeight γ L m k)) ∧
          @eLpNorm _ _ _ _ mΩ rem 4 μ ≤ ρ ∧
          (cond (copyNorm rem) ≤ᵐ[completedLaw M] Y) ∧
          (∀ a, (E.index a).Admissible D 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p)) ≤ ρ := by
  obtain ⟨Cs, ε, γs, hCs, hε, -, hγs, -, HS⟩ :=
    fo_oneShell_sample d hd hcstar.1 hκ.1 hκ.2 j Nstar hj hNstar hs hsN
  obtain ⟨Ecap, hEcap, Hcap⟩ := fo_oneShell_cap_copies d hd j
  refine ⟨Ecap, fun Estar N D hEs hNs hN4 hD ↦ ?_⟩
  have hN : 1 ≤ N := by
    have hu : 0 ≤ Estar / Real.log 3 := div_nonneg (hEcap.trans hEs) (Real.log_nonneg (by norm_num))
    have h := (le_max_right _ _).trans_lt hN4
    have h' : (0 : ℝ) < N := by linarith only [hu, h]
    exact Nat.succ_le_of_lt (by exact_mod_cast h')
  have hD₁ : N * 3 + 6 ≤ D := by omega
  have hD₂ : 18 ≤ D := by omega
  obtain ⟨Cfr, γp, hCfr, hγp, HP⟩ := Weighted.exists_eLpNorm_pureFactor_le_profile d hd hcstar.1
    hκ.1 hs₀ ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδ (zero_le_one.trans hCX) D 0
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  have hCt₁ := hCfr.trans hCt
  obtain ⟨Cg, cg, hCg, hcg, HG⟩ := exists_oneShell_grid_max_expansion d hd hcstar hκ Nstar hs₀ hcT hCt₁
  obtain ⟨Cf, γf, hCf, hγf, HF⟩ := exists_oneShell_cap_expansion d hcstar.1
  let K : ℝ := 1 + Real.log 6 + ((Nstar : ℝ) + 1) + d * ((Nstar : ℝ) + 2) * Real.log 3
  let Q : ℝ := 16 * ((D : ℝ) + 3)
  let Mq : ℝ := max K ((8 + 2 * (N : ℝ)) * Q)
  have hQ : 1 ≤ Q := by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hMq : 1 ≤ Mq := hQ.trans ((le_mul_of_one_le_left (zero_le_one.trans hQ) (by linarith [Nat.cast_nonneg (α := ℝ) N])).trans (le_max_right _ _))
  let G := Cg * Real.sqrt Mq
  let J := (j : ℝ) + 2
  let Z := J * G
  let Uc := 4 * (Z + 1)
  let Cthr := max (4 * Cf) (2 * G + 3)
  have hG : 0 < G := mul_pos (zero_lt_one.trans_le hCg) (Real.sqrt_pos.2 (zero_lt_one.trans_le hMq))
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hZ : 0 < Z := mul_pos (zero_lt_one.trans_le hJ) hG
  have hthr : 3 ≤ Cthr := (by dsimp only [Cthr]; exact le_max_of_le_right (by linarith only [hG]))
  obtain ⟨γr, hγr, hγr256, HR⟩ := exists_oneShell_rare_expansion hκ.1 hNs hN4
    (by linarith only [hthr] : 1 ≤ Cthr)
  obtain ⟨γn, hγn, _, HN⟩ := exists_oneShell_smallness hκ.1 hZ
    (zero_lt_one.trans_le hMq) (lt_min hcg.1 one_pos) (2 * j / ε)
  let C := max Cs (Cs * Cs * Uc + 1)
  have hUc : 0 ≤ Uc := by dsimp only [Uc]; positivity
  have hC : 1 ≤ C := le_max_of_le_right (le_add_of_nonneg_left (by positivity))
  refine ⟨C, cg, hC, hcg, fun c hc ↦ ?_⟩
  obtain ⟨γg, hγg, HG⟩ := HG c hc
  refine ⟨min γg (min γp (min γf (min γr (min γn γs)))),
    ⟨lt_min hγg.1 (lt_min hγp.1 (lt_min hγf (lt_min hγr (lt_min hγn hγs)))),
      (min_le_left _ _).trans hγg.2⟩, ?_⟩
  intro γ p hr M hM hR h rs n L' L m hm hL hsc i V hV hrot T hroot k hk hkm ν μ mΩ copyNorm cond ρ
  obtain rfl : M.gamma = γ := hM.1
  subst L'
  obtain ⟨hg, hpure, hf, hrare, hn, hsl⟩ :
      M.gamma ≤ γg ∧ M.gamma ≤ γp ∧ M.gamma ≤ γf ∧ M.gamma ≤ γr ∧ M.gamma ≤ γn ∧ M.gamma ≤ γs := by
    simpa only [le_min_iff] using hr.2.1
  have hγ : 0 < M.gamma := hr.1
  have hγ₁ : M.gamma ≤ 1 := hg.trans (hγg.2.trans (by norm_num))
  have hp : 2 ≤ p := hr.2.2.1
  have hc₁ : c ≤ 1 := hc.2.trans hcg.2
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨hThreshold, hh₁, -, hSmall, hOrder⟩ := HN hc₁ ⟨hγ, hn, hr.2.2⟩ h hh
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh₁
  have hhP : (0 : ℝ) < h := zero_lt_one.trans_le hhR
  have hjP : 0 < j := zero_lt_two.trans_le hj
  have hspan : m - V.scale = ((j : ℤ) + 1) * h := by
    rw [show m - V.scale = (m - L) + (L - V.scale) by ring, hm, hL]
    ring
  have hspan' : m ≤ V.scale + (Nstar : ℤ) * h := by
    have h₁ : ((j : ℤ) + 1) ≤ Nstar := by exact_mod_cast hNstar
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg h)
    omega
  let q := Q * p
  have hq : 16 ≤ q := by
    have hQ' : 16 ≤ Q := by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) D]
    exact hQ'.trans (le_mul_of_one_le_right (zero_le_one.trans hQ) (one_le_two.trans hp))
  have hs₄ : s ≤ 1 / 4 := by
    have hN' : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
    have hmul := mul_le_mul_of_nonneg_left hN' (show 0 ≤ s * 128 by positivity)
    rw [mul_one, mul_assoc] at hmul
    linarith only [hmul.trans hsN]
  let rad := radiusProfile Ct p M.gamma rs
  let μ' := copyLaw M (ν.prod ν)
  let m' := copySigma M (ν.prod ν)
  let : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d) :=
    MeasurableSpace.pi.prod Prod.instMeasurableSpace
  let δ := ε / (2 * (j : ℝ) * h)
  let σ := sigmaBar M V.scale
  have hσ : 0 < σ := (Annealed.sigmaBar M V.scale).2
  let Ymax := oneShellGridMax M (s / 8) σ V.scale L m k
  have hYmax : Measurable Ymax := measurable_oneShellGridMax M (by positivity) hσ _ _ _ _
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  have hpureM : (inferInstance : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d)) ≤ m' :=
    fun _ hb ↦ MeasurableSet.nullMeasurableSet hb
  obtain ⟨EY, hEg, hEgNorm⟩ := HG ⟨hγ, hg, hr.2.2⟩ M hM hR V hrot T hroot k L m hk
    hsc.2.1 hsc.2.2 hspan' (s / 8) ⟨hst, by linarith only [hs₄]⟩ CX δcnt ε₀
  let sqrtRange := Real.sqrt ((p + h) * M.gamma)
  have hqcap : (8 + 2 * (N : ℝ)) * q ≤ Mq * (p + h) := by
    rw [show (8 + 2 * (N : ℝ)) * q = ((8 + 2 * (N : ℝ)) * Q) * p by dsimp only [q]; ring]
    exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (by positivity)) (by linarith only [hp])
      (zero_le_one.trans hMq)
  have hgridUp : 1 + Real.log 6 + ((m : ℝ) - V.scale + 1) +
      d * ((m : ℝ) - V.scale + 2) * Real.log 3 ≤ Mq * (p + h) := by
    have hm' : (m : ℝ) - V.scale ≤ Nstar * h := by exact_mod_cast
      (show m - V.scale ≤ (Nstar : ℤ) * h by omega)
    have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog₆ : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (m : ℝ) - V.scale + 2 ≤ (Nstar + 2 : ℝ) * h by
        nlinarith only [hm', hhR]) (Nat.cast_nonneg d)) hlog
    have h₂ := mul_le_mul_of_nonneg_left hhR hlog₆
    calc
      _ ≤ K * h := by dsimp only [K]; nlinarith only [hm', h₁, h₂, hhR]
      _ ≤ _ := mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left (by linarith only [hp])) hhP.le
        (zero_le_one.trans hMq)
  have hEY (w : ℝ) (hw₁ : 1 ≤ w) (hw : w ≤ Mq * (p + h)) :
      EY.norm CX rad (ENNReal.ofReal w) ≤ ENNReal.ofReal (G * sqrtRange) := by
    apply os5_grid_norm hγ hhP (by linarith only [hp]) (zero_le_one.trans hCg)
      hMq hw hgridUp (hOrder.trans (min_le_left _ _))
    intro hw'
    exact hEgNorm w hw₁ hw'
  obtain ⟨ι, a, cent, X, hE, hζ, hcη, hXm, hXn, hInd, hGood, hCent, hXmom⟩ :=
    HS M M.gamma hM hsl h hh n V.scale L m hm hL hsc i k hk hkm
  let l : Fin 2 → ℤ := ![m, L]
  let η (z : (ℤ → ShellField d) × ShellField d × ShellField d) (b : ι) : CoeffField d :=
    (coeffField M.nu (l (a b).2) (fun u ↦ oneShellBandCopies k ((a b).1, u) z)).toFun
  let E := {z | IsFoGood s σ V.scale δ (osaX i ∘ Prod.snd ∘ a) (l ∘ Prod.snd ∘ a) (η z)}
  let ζ := fun z ↦ foSigma s σ V.scale m (osaX i ∘ Prod.snd ∘ a) (l ∘ Prod.snd ∘ a) (η z)
  have hδP : 0 < δ := by dsimp only [δ]; positivity
  have hgrid (z : (ℤ → ShellField d) × ShellField d × ShellField d) :=
    oneShell_grid_controls_sample M (k := k) hsc i (s := s) (σ := σ) hδP.le a z
  have hcard : ((Finset.Icc V.scale m).card : ℝ) ≤ J * h := by
    rw [Int.card_Icc]
    have he : (↑((m + 1 - V.scale).toNat) : ℝ) = ((j : ℝ) + 1) * h + 1 := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m + 1 - V.scale)).trans
        (show m + 1 - V.scale = ((j : ℤ) + 1) * h + 1 by linarith only [hspan])
    rw [he]
    dsimp only [J]
    linarith only [hhR]
  let Eco := EY.mulOutside (Z := fun _ ↦ (Finset.Icc V.scale m).card) measurable_const
  let EZ : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs
      (Fin 4) (fun z ↦ ENNReal.ofReal (ζ z)) :=
    ⟨Eco.coeff, Eco.measurable_coeff, Eco.index, Eco.dominates.mono fun z hz ↦ (hgrid z).1.trans hz⟩
  let aγ := ENNReal.ofReal (M.gamma ^ (-(1 / 128) : ℝ))
  let bγ := ENNReal.ofReal (Real.sqrt M.gamma)
  let U := fun z ↦ (1 + aγ * ENNReal.ofReal (ζ z)) ^ 2 * (ENNReal.ofReal (ζ z) + bγ)
  obtain ⟨EU, hUdeg, hUnorm⟩ := exists_oneShell_remainder_polynomial
    (copyOutside_le_copySigma M _ V) EZ hEg aγ bγ
  have hQp : 0 < q := (by norm_num : (0 : ℝ) < 16).trans_le hq
  have h4q : 4 * q ≤ Mq * (p + h) :=
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N] : (4 : ℝ) ≤ 8 + 2 * N) hQp.le).trans hqcap
  have hEZ : EZ.norm CX rad (4 * ENNReal.ofReal q) ≤ ENNReal.ofReal (Z * h * sqrtRange) := by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    refine (EY.norm_mulOutside_const_le (copyOutside_le_copySigma M _ V) _ _ _ _).trans ?_
    have hcard' : ((Finset.Icc V.scale m).card : ℝ≥0∞) ≤ ENNReal.ofReal (J * h) := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
    refine (mul_le_mul' hcard' (hEY _ (by linarith only [hq]) h4q)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [Z]
    ring
  have hUn : EU.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal (Uc * h * sqrtRange) := by
    refine (hUnorm CX rad (ENNReal.ofReal q) (ENNReal.one_le_ofReal.2 (by linarith only [hq]))
      ENNReal.ofReal_ne_top _ hEZ).trans ?_
    have hsmall : aγ * ENNReal.ofReal (Z * h * sqrtRange) ≤ 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_one.2 hSmall
    have hrootγ : Real.sqrt M.gamma ≤ h * sqrtRange := by
      exact (Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le (by linarith only [hp, hhR]))).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) hhR)
    calc
      _ ≤ 4 * (ENNReal.ofReal (Z * h * sqrtRange) + bγ) := by
        have hle : 1 + aγ * ENNReal.ofReal (Z * h * sqrtRange) ≤ 2 :=
          (add_le_add_right hsmall 1).trans_eq (by norm_num)
        have hpow : (1 + aγ * ENNReal.ofReal (Z * h * sqrtRange)) ^ 2 ≤ 4 :=
          (pow_le_pow_left' hle 2).trans_eq (by norm_num)
        exact mul_le_mul' hpow le_rfl
      _ ≤ _ := by
        dsimp only [bγ, Uc]
        rw [← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [hrootγ])
  obtain ⟨EΦ, hΦm, hΦdeg, hΦnorm⟩ := HF M hM hf hsc i k CX δcnt ε₀ h T V rfl hk s₀ rs
    (hYmax.mono hpureM le_rfl) EY hEg
  have h8q : 8 * q ≤ Mq * (p + h) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hQp.le).trans hqcap
  have h48 : 4 * (2 * q) = 8 * q := by ring
  have hEn : EY.norm CX rad (ENNReal.ofReal (4 * (2 * q))) ≤ 1 := by
    refine (hEY _ (by linarith only [hq]) (h48 ▸ h8q)).trans ?_
    have hpow : 1 ≤ M.gamma ^ (-(1 / 128) : ℝ) :=
      (Real.rpow_zero M.gamma).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (by norm_num))
    have hd : G * sqrtRange ≤ M.gamma ^ (-(1 / 128) : ℝ) * (Z * h * sqrtRange) := by
      have hGZ : G ≤ Z := le_mul_of_one_le_left hG.le hJ
      exact ((mul_le_mul_of_nonneg_right hGZ (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hZ.le hhR)
          (Real.sqrt_nonneg _))).trans (le_mul_of_one_le_left (by positivity) hpow)
    exact ENNReal.ofReal_le_one.2 (hd.trans hSmall)
  have hΦq : EΦ.norm CX rad (2 * ENNReal.ofReal q) ≤ ENNReal.ofReal Cthr := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    have hb : 2 * (2 * q) * M.gamma * ((m - L : ℤ) : ℝ) ≤ 1 := by
      have he : ((m - L : ℤ) : ℝ) = h := by exact_mod_cast hm
      rw [he]
      refine (mul_le_mul_of_nonneg_left (show (h : ℝ) ≤ (h : ℝ) ^ 2 by
        rw [pow_two]; exact le_mul_of_one_le_left hhP.le hhR) (by positivity)).trans ?_
      rw [show 2 * (2 * q) = 4 * q by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4q hγ.le) (sq_nonneg _)).trans
        (hOrder.trans (min_le_right _ _))
    have hle : (1 : ℝ≥0∞) + EY.norm CX rad (ENNReal.ofReal (4 * (2 * q))) ≤ 2 :=
      (add_le_add_right hEn 1).trans_eq (by norm_num)
    have hpow : (1 + EY.norm CX rad (ENNReal.ofReal (4 * (2 * q)))) ^ 2 ≤ 4 :=
      (pow_le_pow_left' hle 2).trans_eq (by norm_num)
    refine (hΦnorm rad (2 * q) (by linarith only [hq]) hb).trans
      ((mul_le_mul' hpow (le_refl (ENNReal.ofReal Cf))).trans ?_)
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  let S := oneShellSlopeSize M hsc i k
  have hcᵣ := Hcap hs (hs₄.trans (by norm_num)) M h hh₁ n V.scale L m hspan hsc i σ hσ k
  obtain ⟨-, hSeq⟩ := oneShell_slopeSize_ae M hsc i k
  have hCap :
      S ≤ᵐ[μ'] fun z ↦ ENNReal.ofReal (Real.exp (Ecap * h)) *
        ((1 + Ymax z) ^ 2 * (ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hsc i z.1)) +
          ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hsc i (Function.update z.1 k z.2.1))))) := by
    change ∀ᵐ z ∂M.P.toMeasure.prod (ν.prod ν), S z ≤ _
    filter_upwards [hcᵣ, hSeq] with z hcap hz
    refine (hz.le.trans (ENNReal.ofReal_le_ofReal hcap)).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul_right (oneShell_grid_cap_le M hsc i (σ := σ) (by positivity : 0 < s / 8) z) _
  obtain ⟨B, EB, hBm, hBdom, hBdeg, hBnorm⟩ := HR c M.gamma p hc₁ ⟨hγ, hrare, hr.2.2⟩ h hh
    (copyOutside_le_copySigma M _ V) EY EΦ hEg hΦdeg hEcap hEs hδP
    (ae_of_all _ fun z hz ↦ (hgrid z).2 hz) hCap (hYmax.mono hpureM le_rfl) hΦm
  have hBq : EB.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal (M.gamma ^ 10) := by
    refine hBnorm CX rad _ (ENNReal.one_le_ofReal.2 (by linarith only [hq])) ENNReal.ofReal_ne_top hΦq ?_ ?_
    · have h2N : 2 * (N : ℝ) * q ≤ Mq * (p + h) :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hQp.le).trans hqcap
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hq' : 1 ≤ 2 * (N : ℝ) * q :=
        (by linarith only [hq] : (1 : ℝ) ≤ q).trans
          (le_mul_of_one_le_left hQp.le (by linarith only [hN']))
      refine (mul_le_mul_right (hEY _ hq' h2N) _).trans ?_
      rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 hhP)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (oneShell_sqrt_order_le (one_le_two.trans hp) hγ.le hhR) hG.le).trans
        ((show G * (2 * Real.sqrt (p * M.gamma)) = 2 * G * Real.sqrt (p * M.gamma) by ring).le.trans
          (mul_le_mul_of_nonneg_right (le_max_of_le_right (by linarith only [hG])) (Real.sqrt_nonneg _)))
    · exact os5_threshold_le hthr hε j hjP hhR hThreshold
  let X' := ENNReal.ofReal ∘ X
  let A := ENNReal.ofReal (Cs * M.gamma ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4)
  have hX' : Measurable X' := hXm.ennreal_ofReal
  have hXmom' : @eLpNorm _ _ _ _ m' X' 8 μ' ≤ ENNReal.ofReal (Cs * (h : ℝ) ^ 2) := by
    rw [oneShell_eLpNorm_copyLaw M (ν.prod ν) hX', eLpNorm_ofReal X (ae_of_all _ hXn)]
    exact hXmom
  have hUm : Measurable U := ((hζ.ennreal_ofReal.const_mul aγ).const_add 1).pow_const (2 : ℕ)
    |>.mul (hζ.ennreal_ofReal.add_const bγ)
  have hGd : ∀ᵐ z ∂M.P.toMeasure.prod (ν.prod ν), z ∈ E →
      ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hsc i z.1 -
        resampledSlope M hsc i k z.1 z.2.1)) ≤ cent z + A * (X' z * U z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz hEz
    refine (hz z.2.1 z.2.2 hEz).trans_eq ?_
    have hζn := foSigma_nonneg hs σ V.scale m (osaX i ∘ Prod.snd ∘ a) (l ∘ Prod.snd ∘ a) (η z)
    exact congrArg (cent z + ·) (os5_good_ofReal (by positivity) (hXn z)
      (Real.rpow_nonneg hγ.le _) (Real.sqrt_nonneg _) hζn)
  have hind := oneShell_copy_indep_lower M (ν.prod ν) V.scale hInd
  have hind' : @Indep _ (MeasurableSpace.comap Prod.fst (sigmaLE M V.scale Set.univ))
      (MeasurableSpace.comap X' inferInstance) m' μ' :=
    indep_of_indep_of_le hind le_rfl
      (ENNReal.measurable_ofReal.comp (comap_measurable X)).comap_le
  have hPure (J : PureIndex RootAtom) (hJ : J.Admissible D 0) :
      @eLpNorm _ _ _ _ m' (fun z ↦ J.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V V.scale)
        (rootError M.nu M.gamma (sigmaBar M) V V.scale s₀ rs) z.1) 8 μ' ≤ J.profile CX rad := by
    have hf := measurePreserving_copyLaw M (ν.prod ν) (measurePreserving_fst (μ := M.P.toMeasure))
    have hm := (measurable_pureFactor M M.nu_pos M.gamma (fun l ↦ (Annealed.sigmaBar M l).2)
      CX δcnt ε₀ h T V le_rfl s₀ rs J).mono (sigmaLE_le_completedSigma M V.scale _) le_rfl
    refine (eLpNorm_comp_measurePreserving (p := 8) hm.aestronglyMeasurable hf).le.trans ?_
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by
      rw [← ENNReal.ofReal_ofNat (n := 8)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hp]))).trans
      (HP hc₁ ⟨hγ, hpure, hr.2.2⟩ M hM hR hcT.1 hCt h T V le_rfl J hJ.1 hJ.2.1)
  let : Fintype (Expansion.PowerIndex (Unit ⊕ Fin 4) 1) := oneShell_powerFintype _ _
  let : Fintype (Expansion.PowerIndex (Fin 4) (N - 1)) := oneShell_powerFintype _ _
  have hU₀ : ∀ j, (EU.index j).Admissible D 0 := fun j ↦
    ⟨(hUdeg j).1.trans (by omega), (hUdeg j).2⟩
  have hB₀ : ∀ j, (EB.index j).Admissible D 0 := fun j ↦
    ⟨(hBdeg j).1.trans hD₁, (hBdeg j).2⟩
  obtain ⟨hc₁m, hr₁m, hsplit, hplain, Y, F, hF, hY, hFq⟩ :=
    oneShell_assemble_remainder M hsc i k CX δcnt ε₀ h T V le_rfl s₀ rs hE hcη hX' hUm A
      hGd hBdom hBm hind' EU EB hU₀ hB₀ rad q hq
      (fun j ↦ hPure _ ⟨(EU.admissible_power hUdeg 1 j).1.trans hD₂,
        (EU.admissible_power hUdeg 1 j).2⟩) (fun j ↦ hPure _ (hB₀ j))
  have hBudget : A * @eLpNorm _ _ _ _ m' X' 8 μ' * EU.norm CX rad (ENNReal.ofReal q) +
      EB.norm CX rad (ENNReal.ofReal q) ≤ ρ := by
    refine (add_le_add (mul_le_mul' (mul_le_mul_right hXmom' _) hUn) hBq).trans ?_
    dsimp only [A, ρ, sqrtRange]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((os5_remainder_arithmetic hγ hγ₁ (one_le_two.trans hp) hhR
      hCs.le hCs.le hUc).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
      (Real.sqrt_nonneg _)
  refine ⟨oneShellSecondMean ν cent, _, Y, F, hc₁m, hr₁m, hsplit, ?_,
    hplain.trans hBudget, hY, hF, hFq.trans hBudget⟩
  simp_rw [copyNorm, oneShell_second_mean_iterated ν ν]
  exact hCent.mono fun _ hz ↦ hz.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      (oneShellWeight_nonneg _ hkm)))

end AnomalousScaling.FirstOrder
