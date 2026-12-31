module

public import AnomalousScaling.Interfaces.TwoLevelChain
import AnomalousScaling.TwoLevel.Descent.Deterministic
import AnomalousScaling.TwoLevel.Descent.Majorant
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.TwoLevel.WindowAB.MomentRange
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Error

/-!
# From the child to the grandchild

AZ Lemma `l.two.descent` (`09:322-358`), in the form of the interface statement
`AnomalousScaling.Interfaces.twoDescentStmt`: the deterministic iteration of
`AnomalousScaling.TwoLevel.exists_descent_deterministic` combined with the root expansions of the comparison
errors (`l.two.window`) and of the exceptional term (`l.root.threshold`(i)). The errors are used
at the index `1/32`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

private theorem descent_certify {d : ℕ} [NeZero d] (M : ABKModel d)
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {s₀ rs Ct p γ : ℝ} (hγ : M.gamma = γ) {D D₀ : ℕ} (hD : 16 * D₀ ≤ D)
    {ι : Type} [Countable ι] {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hY : AEMeasurable Y M.P.toMeasure)
    (E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y)
    (hE : ∀ j, (E.index j).Admissible D₀ 0) {Q b : ℝ}
    (hB : ∀ q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p)),
      E.norm CX (radiusProfile Ct p γ rs) q ≤ ENNReal.ofReal b) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 0 Y
      (AnomalousScaling.Interfaces.orderBound Q p b) := by
  refine ⟨hY, ?_⟩
  rw [hγ]
  refine ⟨ι, inferInstance, E, fun j ↦ ?_, fun j ↦ ?_, fun q ↦ ?_⟩
  · exact ⟨(hE j).1.trans (by omega), (hE j).2.1.trans (Nat.zero_le _), (hE j).2.2⟩
  · have H := E.admissible_power hE 15 j
    exact ⟨H.1.trans (by omega), H.2.1.trans (by omega), H.2.2⟩
  · by_cases hq : q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p))
    · simpa only [AnomalousScaling.Interfaces.orderBound, ite_eq_left hq] using hB q hq
    · simp only [AnomalousScaling.Interfaces.orderBound, ite_eq_right hq, le_top]

private theorem descent_weight_sum {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (a b : ℤ) :
    ∑ l ∈ Finset.Ico a b, θ ^ (l - a) ≤ (1 - θ)⁻¹ := by
  have hinj : Set.InjOn (fun l : ℤ ↦ (l - a).toNat) (Finset.Ico a b) := by
    intro x hx y hy h
    rw [Finset.coe_Ico, Set.mem_Ico] at hx hy
    simp only at h
    omega
  have hsum : ∑ l ∈ Finset.Ico a b, θ ^ (l - a) =
      ∑ n ∈ (Finset.Ico a b).image (fun l ↦ (l - a).toNat), θ ^ n := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hsum, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun n _ ↦ pow_nonneg h0 n

private theorem descent_limit {x K 𝔡 : ℝ} (hK : 0 ≤ K) (h : ∀ η > 0, x ≤ K * (𝔡 + η)) :
    x ≤ K * 𝔡 := by
  refine le_of_forall_pos_le_add fun e he ↦ ?_
  have hK1 : 0 < K + 1 := by linarith only [hK]
  have h1 : K * (e / (K + 1)) ≤ e := by
    rw [← mul_div_assoc, div_le_iff₀ hK1]
    nlinarith only [he, hK]
  refine (h _ (div_pos he hK1)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl h1

/-- The grandchild lies well inside the child, and is centred on the root lattices. -/
private theorem descent_geometry {d : ℕ} {n L' L m : ℤ} {i : (Fin d → ℤ) × (Fin d → ℤ)}
    (hi : i ∈ pairIndex d n L' L m) (hL : L' < L) :
    (∀ l ≤ L - 1, cube (latticePt n i.2) l ⊆ cube (latticePt n i.1) L) ∧
      ∀ s : ℤ, n + 2 ≤ s → s ≤ L' →
        ∃ j : Fin d → ℤ, latticePt n i.2 = (3 : ℝ) ^ (s - 2) • fun a ↦ (j a : ℝ) := by
  obtain ⟨⟨hd1, _⟩, hd2, hc⟩ := hi
  constructor
  · intro l hl y hy
    have hzw : latticePt n i.2 - latticePt n i.1 ∈ cube (0 : Vec d) (L - 2) := by
      have he : latticePt n i.2 - latticePt n i.1 =
          (3 : ℝ) ^ n • fun a ↦ (((i.2 - i.1) a : ℤ) : ℝ) := by
        funext a
        simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, mul_sub]
      rw [he]
      exact ⟨_, hc, zero_add _⟩
    rw [mem_cube_iff_norm_sub_lt] at hy hzw ⊢
    rw [sub_zero] at hzw
    have h1 : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ (L - 1) := zpow_le_zpow_right₀ (by norm_num) hl
    have h2 : (3 : ℝ) ^ (L - 1) = (3 : ℝ) ^ (L - 2) * 3 := by
      rw [← zpow_add_one₀ (by norm_num)]
      congr 1
      omega
    have h3 : (3 : ℝ) ^ L = (3 : ℝ) ^ (L - 2) * 9 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    have h4 := norm_sub_le_norm_sub_add_norm_sub y (latticePt n i.2) (latticePt n i.1)
    have h5 : (0 : ℝ) < (3 : ℝ) ^ (L - 2) := zpow_pos (by norm_num) _
    linarith only [h1, h2, h3, h4, h5, hy, hzw]
  · intro s hns hsL
    have hdvd (a : Fin d) : (3 : ℤ) ^ (s - 2 - n).toNat ∣ i.2 a := by
      have h1 : (3 : ℤ) ^ (s - 2 - n).toNat ∣ i.1 a :=
        (pow_dvd_pow 3 (by omega)).trans (hd1 a)
      have h2 : (3 : ℤ) ^ (s - 2 - n).toNat ∣ (i.2 - i.1) a :=
        (pow_dvd_pow 3 (by omega)).trans (hd2 a)
      have h := dvd_add h2 h1
      rwa [Pi.sub_apply, sub_add_cancel] at h
    choose j hj using hdvd
    refine ⟨j, funext fun a ↦ ?_⟩
    have hs : (3 : ℝ) ^ (s - 2) = (3 : ℝ) ^ n * (3 : ℝ) ^ (s - 2 - n).toNat := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    simp only [latticePt, Pi.smul_apply, smul_eq_mul]
    rw [hj a, hs]
    push_cast
    ring

/-- AZ Lemma `l.two.descent` (`09:322-358`). -/
theorem two_descent : AnomalousScaling.Interfaces.twoDescentStmt := by
  intro d _ hd cstar κ hcstar hκ ε₀ δcnt CX _ _ _ J0 Nstar s₀ cT _ hs₀ hcT
  obtain ⟨t, Cd, ht, hCd, Hdet⟩ := exists_descent_deterministic d
  obtain ⟨_, _, Hdiff⟩ := AnomalousScaling.Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γd, hγd, Hdiff⟩ := Hdiff cstar hcstar.1
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨((d : ℝ) + 2) / 2 * J0 * Real.log 3, fun Estar N D hE₀ hNs hN4 hD ↦ ?_⟩
  have hEstar : 0 ≤ Estar := le_trans (by positivity) hE₀
  have hN : 1 ≤ N := by
    have h1 := (le_max_right _ _).trans_lt hN4
    have h2 : 0 ≤ Estar / Real.log 3 := div_nonneg hEstar hlog.le
    have h3 : (0 : ℝ) < N := by linarith only [h1, h2]
    exact Nat.cast_pos.1 h3
  refine ⟨1, le_rfl, fun {Ct Q} hCt hQ ↦ ?_⟩
  obtain ⟨Ae, ce, hAe, hce, Herr⟩ :=
    exists_two_window_error_expansion d hd hcstar hκ Nstar (cT := cT) hs₀ hcT hCt
  set Rq : ℝ := max 12 (4 * (N : ℝ)) * Q with hRq
  have hRq12 : 12 ≤ Rq :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (le_trans (by norm_num) (le_max_left _ _)) hQ)
  have hRq0 : 0 ≤ Rq := le_trans (by norm_num) hRq12
  set Ab : ℝ := Ae * Real.sqrt Rq with hAb
  have hAb0 : 0 ≤ Ab := mul_nonneg (zero_le_one.trans hAe) (Real.sqrt_nonneg _)
  set B : ℝ := max 3 Ab with hBdef
  have hB3 : 3 ≤ B := le_max_left _ _
  set θ : ℝ := (3 : ℝ) ^ (-(4 / 5) : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hθi : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hθ1.le)
  set C : ℝ := max (Cd * 3 * 128) (Cd * ((1 - θ)⁻¹ * Ab + 1)) with hC
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  have hCdC : Cd ≤ C := le_trans (by linarith only [hCd0]) (le_max_left _ _)
  refine ⟨C, ce, hCd.trans hCdC, hce, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨γe, hγe, Herr⟩ := Herr c₁ hc₁
  set R2 : ℝ := Rq + (((J0 : ℝ) * Ab + 1) ^ 2 + Nstar) * ce with hR2
  have hR20 : 0 < R2 := by
    have : 0 ≤ (((J0 : ℝ) * Ab + 1) ^ 2 + Nstar) * ce := mul_nonneg (by positivity) hce.1.le
    linarith only [hRq12, this, hR2]
  obtain ⟨γm, hγm, _, Hroom⟩ := exists_two_window_moment_room (A := 1) (R := R2) (a₀ := ce)
    (H := ((J0 : ℝ) + 1) / t) hκ.1 one_pos hR20 hce.1
  obtain ⟨γx, hγx, _, Hx⟩ := exists_descent_expansions (B := B) hκ.1 hNs hN4 hN
    (le_trans (by norm_num) hB3)
  refine ⟨min γe (min γm (min γx γd)),
    ⟨lt_min hγe.1 (lt_min hγm (lt_min hγx hγd.1)), (min_le_left _ _).trans hγe.2⟩, ?_⟩
  intro γ p hr M hshell hrot h hh n L' L m h3 hsc i hi c Wz Vl rs adm
  have hγ : 0 < γ := hr.1
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hre : (γ, p) ∈ admissibleRange κ c₁ γe := ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩
  have hrm : (γ, p) ∈ admissibleRange κ c₁ γm :=
    ⟨hr.1, hr.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)), hr.2.2⟩
  have hrx : (γ, p) ∈ admissibleRange κ c₁ γx :=
    ⟨hr.1, hr.2.1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hr.2.2⟩
  have hγd' : γ ≤ γd :=
    hr.2.1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ256 : γ ≤ 1 / 256 := hre.2.1.trans hγe.2
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have htoNat : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  have hroom := Hroom hrm (hc₁.2.trans hce.2)
  simp only [htoNat] at hroom
  obtain ⟨hh1, hhH, _, hroom⟩ := hroom
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  rw [le_div_iff₀ (mul_pos hγ (pow_pos hh0 2))] at hroom
  -- the smallness conditions contained in the moment room
  have hbase : 0 ≤ γ * (h : ℝ) ^ 2 * (p + h) := by positivity
  have hpart (u : ℝ) (hu : u * ce ≤ R2) : u * (γ * (h : ℝ) ^ 2 * (p + h)) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hce.1
    calc u * (γ * (h : ℝ) ^ 2 * (p + h)) * ce
        = (u * ce) * (γ * (h : ℝ) ^ 2 * (p + h)) := by ring
      _ ≤ R2 * (γ * (h : ℝ) ^ 2 * (p + h)) := mul_le_mul_of_nonneg_right hu hbase
      _ = R2 * (p + h) * (γ * (h : ℝ) ^ 2) := by ring
      _ ≤ 1 * ce := by rw [one_mul]; exact hroom
  have hsmallJ : ((J0 : ℝ) * Ab + 1) * h * Real.sqrt (p * γ) ≤ 1 := by
    have h1 := hpart (((J0 : ℝ) * Ab + 1) ^ 2) (by
      have : 0 ≤ (Nstar : ℝ) * ce := mul_nonneg (Nat.cast_nonneg _) hce.1.le
      linarith only [hRq0, this, hR2])
    have h2 : γ * (h : ℝ) ^ 2 * p ≤ γ * (h : ℝ) ^ 2 * (p + h) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh0]) (by positivity)
    have h4 := (mul_le_mul_of_nonneg_left h2 (sq_nonneg ((J0 : ℝ) * Ab + 1))).trans h1
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp0 hγ.le), one_pow]
    exact le_of_eq_of_le (by ring) h4
  have hsmallN : γ * ((Nstar : ℝ) * h) ≤ 1 := by
    have h1 := hpart Nstar (by
      have : 0 ≤ ((J0 : ℝ) * Ab + 1) ^ 2 * ce := mul_nonneg (sq_nonneg _) hce.1.le
      linarith only [hRq0, this, hR2])
    refine le_trans ?_ h1
    have h2 : (h : ℝ) * 1 ≤ (h : ℝ) * (h * (p + h)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hh1
        (by linarith only [hp, hh1])) hh0.le
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) Nstar) hγ.le)
    calc γ * ((Nstar : ℝ) * h) = (Nstar : ℝ) * γ * ((h : ℝ) * 1) := by ring
      _ ≤ (Nstar : ℝ) * γ * ((h : ℝ) * (h * (p + h))) := h4
      _ = (Nstar : ℝ) * (γ * (h : ℝ) ^ 2 * (p + h)) := by ring
  obtain ⟨hL'L, hLm, _, _, hhL, hLJ, _, hnc, hmN⟩ := hsc
  have hcL' : c ≤ L' := by simp only [c]; omega
  obtain ⟨hsub, hlattice⟩ := descent_geometry hi hL'L
  set z : Vec d := latticePt n i.2 with hz
  set I : Finset ℤ := Finset.Ico L' L with hI
  have hcard : (I.card : ℝ) ≤ (J0 : ℝ) * h := by
    have h1 : I.card ≤ J0 * h := by
      rw [hI, Int.card_Ico, Int.toNat_le]
      exact_mod_cast hLJ
    exact_mod_cast h1
  set ε : ℤ → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun k ω ↦ ENNReal.ofReal (cubeError M (1 / 32) z k L ω) with hε
  set α : ℝ := ((J0 : ℝ) * h + 1)⁻¹ with hα
  have hlarge : ((J0 : ℕ) + 1 : ℝ) / t ≤ h := hhH
  have hweights := two_window_threshold_weights hh1 ht hlarge
  have hα0 : 0 < α := hweights.1
  have hα3 : (h : ℝ) ^ (-3 : ℝ) ≤ t * α := hweights.2.2.1
  have htα : 0 < t * α := mul_pos ht hα0
  set Ec : ℝ := Real.log 3 * (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) / h with hEc
  have hLL : (0 : ℝ) ≤ (L : ℝ) - L' := sub_nonneg.2 (by exact_mod_cast hL'L.le)
  have hLLJ : (L : ℝ) - L' ≤ (J0 : ℝ) * h := by exact_mod_cast hLJ
  have hcap : Real.exp (Ec * h) = (3 : ℝ) ^ (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), hEc, div_mul_cancel₀ _ hh0.ne']
  have hEc0 : 0 ≤ Ec :=
    div_nonneg (mul_nonneg hlog.le (div_nonneg (mul_nonneg hLL (by positivity)) zero_le_two))
      hh0.le
  have hEcs : Ec ≤ Estar := by
    refine le_trans ?_ hE₀
    rw [hEc, div_le_iff₀ hh0]
    have h1 := mul_le_mul_of_nonneg_left hLLJ
      (show 0 ≤ Real.log 3 * (((d : ℝ) + 2) / 2) by positivity)
    calc Real.log 3 * (((L : ℝ) - L') * ((d : ℝ) + 2) / 2)
        = Real.log 3 * (((d : ℝ) + 2) / 2) * ((L : ℝ) - L') := by ring
      _ ≤ Real.log 3 * (((d : ℝ) + 2) / 2) * ((J0 : ℝ) * h) := h1
      _ = ((d : ℝ) + 2) / 2 * J0 * Real.log 3 * h := by ring
  set T := descentTail I ε (ENNReal.ofReal α) (ENNReal.ofReal (t * α))
    (ENNReal.ofReal (Real.exp (Ec * h))) with hT
  set Yflat : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (Cd * 3) * ((1 + ∑ k ∈ I, ε k ω) ^ 6 * (1 + T ω)) with hYflat
  set Ysharp : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal Cd * (∑ k ∈ I, ENNReal.ofReal (θ ^ (k - L')) * ε k ω + T ω)
    with hYsharp
  have hεm (k : ℤ) (hk : k ∈ I) : Measurable (ε k) := by
    rw [hI, Finset.mem_Ico] at hk
    exact ENNReal.measurable_ofReal.comp
      (two_window_cubeError_measurable M (by norm_num) z k L hk.2.le)
  have hsumm (w : ℤ → ℝ≥0∞) : Measurable fun ω ↦ ∑ k ∈ I, w k * ε k ω :=
    Finset.measurable_sum I fun k hk ↦ measurable_const.mul (hεm k hk)
  have hTm : Measurable T :=
    Measurable.indicator measurable_const (measurableSet_lt measurable_const (hsumm _))
  have hYfm : Measurable Yflat :=
    measurable_const.mul (((measurable_const.add (Finset.measurable_sum I hεm)).pow_const 6).mul
      (measurable_const.add hTm))
  have hYsm : Measurable Ysharp := measurable_const.mul ((hsumm _).add hTm)
  have key : ∀ s : ℤ, c ≤ s → s ≤ L' →
      AnomalousScaling.Interfaces.IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D s Yflat
          (AnomalousScaling.Interfaces.orderBound Q p C) ∧
        AnomalousScaling.Interfaces.IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D s Ysharp
          (AnomalousScaling.Interfaces.orderBound Q p (C * Real.sqrt (p * γ))) := by
    intro s hcs hsL
    have main : ∀ V : Window d, V.scale = s → (V.rot : Mat d) = 1 → ∀ (cV : ℤ) (Tm : Finset ℤ),
        IsRoot h Nstar V cV Tm →
        IsAdmissibleAtRoot M CX δcnt ε₀ h Tm V cV s₀ rs Ct p D 0 Yflat
            (AnomalousScaling.Interfaces.orderBound Q p C) ∧
          IsAdmissibleAtRoot M CX δcnt ε₀ h Tm V cV s₀ rs Ct p D 0 Ysharp
            (AnomalousScaling.Interfaces.orderBound Q p (C * Real.sqrt (p * γ))) := by
      intro V hVs hVr cV Tm hroot
      have hεE : ∀ k ∈ I, ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h Tm V cV s₀ rs ι (ε k),
            (∀ j, (E.index j).Admissible 3 0) ∧
            ∀ r ∈ Set.Icc 1 (max 12 (4 * (N : ℝ≥0∞)) * ENNReal.ofReal (Q * p)),
              E.norm CX (radiusProfile Ct p γ rs) r ≤
                ENNReal.ofReal (Ab * Real.sqrt (p * γ)) := by
        intro k hk
        rw [hI, Finset.mem_Ico] at hk
        have H := Herr hre M hshell hrot
        dsimp only at H
        rw [htoNat] at H
        have hx := hlattice s (by omega) hsL
        rw [← hVs] at hx
        have H' := H V hVr cV Tm hroot z k L hx (by omega) (by omega) hk.2.le (1 / 32)
          ⟨hs₀.2, by norm_num⟩ CX δcnt ε₀
        obtain ⟨ι, hι, E, hE, hEn⟩ := H'
        refine ⟨ι, hι, E, fun j ↦ (hE j).1, fun r hr' ↦ ?_⟩
        have hRp : max 12 (4 * (N : ℝ≥0∞)) * ENNReal.ofReal (Q * p) =
            ENNReal.ofReal (Rq * p) := by
          rw [hRq, mul_assoc,
            ENNReal.ofReal_mul (le_trans (by norm_num : (0 : ℝ) ≤ 12) (le_max_left _ _))]
          congr 1
          rw [ENNReal.ofReal_max, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        rw [hRp] at hr'
        have hrt : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr'.2
        have hq1 : 1 ≤ r.toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hrt hr'.1
        have hq2 : r.toReal ≤ Rq * p := by
          have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr'.2
          rwa [ENNReal.toReal_ofReal (mul_nonneg hRq0 hp0)] at h
        have hq3 : r.toReal ≤ ce / (γ * (h : ℝ) ^ 2) := by
          rw [le_div_iff₀ (mul_pos hγ (pow_pos hh0 2))]
          refine le_trans (mul_le_mul_of_nonneg_right (hq2.trans ?_) (by positivity)) hroom
          have h1 : Rq ≤ R2 := le_add_of_nonneg_right (mul_nonneg (by positivity) hce.1.le)
          exact mul_le_mul h1 (le_add_of_nonneg_right hh0.le) hp0 hR20.le
        have hn := hEn r.toReal ⟨hq1, hq3⟩
        rw [ENNReal.ofReal_toReal hrt] at hn
        refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
        have hmax : max p r.toReal ≤ Rq * p :=
          max_le (le_mul_of_one_le_left hp0 (le_trans (by norm_num) hRq12)) hq2
        rw [hAb, mul_assoc, ← Real.sqrt_mul hRq0, ← mul_assoc Rq]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hmax hγ.le)) (zero_le_one.trans hAe)
      have hb : 0 ≤ Ab * Real.sqrt (p * γ) := mul_nonneg hAb0 (Real.sqrt_nonneg _)
      have hsmall : (I.card : ℝ≥0∞) * ENNReal.ofReal (Ab * Real.sqrt (p * γ)) ≤ 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_le_one]
        refine (mul_le_mul_of_nonneg_right hcard hb).trans (le_trans ?_ hsmallJ)
        have : 0 ≤ (h : ℝ) * Real.sqrt (p * γ) := mul_nonneg hh0.le (Real.sqrt_nonneg _)
        linarith only [this]
      have hcardα : (I.card : ℝ≥0∞) * ENNReal.ofReal α ≤ 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_le_one, hα, ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith only [hcard]
      have hαb : (I.card : ℝ≥0∞) * ENNReal.ofReal α * ENNReal.ofReal (Ab * Real.sqrt (p * γ)) ≤
          ENNReal.ofReal (B * Real.sqrt (p * γ)) := by
        refine (mul_le_of_le_one_left' hcardα).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      have htB : (h : ℝ) ^ (-B) ≤ t * α :=
        (Real.rpow_le_rpow_of_exponent_le hh1 (neg_le_neg hB3)).trans hα3
      have Hx' := fun a : ℝ≥0∞ ↦ Hx c₁ γ p (hc₁.2.trans hce.2) hrx h hh
        (m := completedSigma M) (μ := completedLaw M) (outsideSigma_le_completedSigma M V)
        I ε CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (Q * p))
        (ENNReal.ofReal (Ab * Real.sqrt (p * γ))) ENNReal.ofReal_ne_top hεE hsmall
        Ec (t * α) hEc0 hEcs htα htB (ENNReal.ofReal α) hαb a
        (fun k ↦ ENNReal.ofReal (θ ^ (k - L')))
      have hD' : 16 * (18 + 3 * N) ≤ D := by omega
      constructor
      · obtain ⟨ι, hι, F, hF, hFn⟩ := (Hx' (ENNReal.ofReal (Cd * 3))).1
        refine descent_certify M hshell.1 hD' hYfm.aemeasurable F hF fun q hq ↦
          (hFn q hq).trans ?_
        rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      · obtain ⟨ι, hι, F, hF, hFn⟩ := (Hx' (ENNReal.ofReal Cd)).2
        refine descent_certify M hshell.1 hD' hYsm.aemeasurable F hF fun q hq ↦
          (hFn q hq).trans ?_
        have hsq : 0 ≤ Real.sqrt (p * γ) := Real.sqrt_nonneg _
        have hw : ∑ k ∈ I, ENNReal.ofReal (θ ^ (k - L')) ≤ ENNReal.ofReal (1 - θ)⁻¹ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (zpow_pos hθ0 _).le]
          exact ENNReal.ofReal_le_ofReal (descent_weight_sum hθ0.le hθ1 _ _)
        have h10 : γ ^ 10 ≤ Real.sqrt (p * γ) := by
          refine (pow_le_of_le_one hγ.le hγ1 (by norm_num)).trans
            (Real.le_sqrt_of_sq_le ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by linarith only [hp, hγ1]) hγ.le
        refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' hw le_rfl)
          (ENNReal.ofReal_le_ofReal h10))).trans ?_
        rw [← ENNReal.ofReal_mul hθi, ← ENNReal.ofReal_add (mul_nonneg hθi hb) hsq,
          ← ENNReal.ofReal_mul hCd0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Cd * ((1 - θ)⁻¹ * Ab + 1) ≤ C := le_max_right _ _
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 hsq)
        ring
    exact ⟨fun V hVs hVr cV Tm hroot ↦ (main V hVs hVr cV Tm hroot).1,
      fun V hVs hVr cV Tm hroot ↦ (main V hVs hVr cV Tm hroot).2⟩
  refine ⟨Yflat, Ysharp, ⟨(key c le_rfl hcL').1, (key L' hcL' le_rfl).1⟩,
    ⟨(key c le_rfl hcL').2, (key L' hcL' le_rfl).2⟩, ?_⟩
  intro ω f g₀ 𝔡 hosc hsol hsize
  have h𝔡 : 0 ≤ 𝔡 :=
    le_trans (mul_nonneg (by positivity) (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _))
      hosc
  have he0 (k : ℤ) : 0 ≤ cubeError M (1 / 32) z k L ω := by
    have := neZero_of_model M
    exact homogErrorS_nonneg (by norm_num) _ _ _ _ _
  set S : ℝ := ∑ k ∈ I, cubeError M (1 / 32) z k L ω with hS
  set W : ℝ := ∑ k ∈ I, θ ^ (k - L') * cubeError M (1 / 32) z k L ω with hW
  set Tr : ℝ := if t < S then (3 : ℝ) ^ (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) else 0 with hTr
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ he0 k
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_pos hθ0 _).le (he0 k)
  have hTr0 : 0 ≤ Tr := by
    rw [hTr]
    split_ifs
    · positivity
    · exact le_rfl
  have hεS : ∑ k ∈ I, ε k ω = ENNReal.ofReal S :=
    (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ he0 k).symm
  have hεW : ∑ k ∈ I, ENNReal.ofReal (θ ^ (k - L')) * ε k ω = ENNReal.ofReal W := by
    rw [hW, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (zpow_pos hθ0 _).le (he0 k)]
    exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_mul (zpow_pos hθ0 _).le).symm
  have hTω : T ω = ENNReal.ofReal Tr := by
    have hiff : ω ∈ {ω | ENNReal.ofReal (t * α) < ∑ k ∈ I, ENNReal.ofReal α * ε k ω} ↔
        t < S := by
      rw [Set.mem_ofPred_eq, ← Finset.mul_sum, hεS, ← ENNReal.ofReal_mul hα0.le,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg htα.le, mul_comm t, mul_lt_mul_iff_right₀ hα0]
    by_cases hS' : t < S
    · rw [hT, descentTail, Set.indicator_of_mem (hiff.2 hS'), hcap, hTr, ite_eq_left hS']
    · rw [hT, descentTail, Set.indicator_of_notMem (mt hiff.1 hS'), hTr, ite_eq_right hS',
        ENNReal.ofReal_zero]
  have hσ : ∀ l, L' ≤ l → l ≤ L - 1 → sigmaBar M l ≤ 3 ^ 2 * sigmaBar M c := by
    intro l hl1 hl2
    have hcl : c ≤ l := hcL'.trans hl1
    have h1 : (sigmaBar M l) ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - c)) * sigmaBar M c :=
      ((Hdiff γ M hshell).2 hγd' c l hcl).2.1
    have h2 : (l : ℝ) - c ≤ (Nstar : ℝ) * h := by
      have : l - c ≤ (Nstar : ℤ) * h := by
        change m - c ≤ (Nstar : ℤ) * h at hmN
        omega
      exact_mod_cast this
    have h4 : (3 : ℝ) ^ (γ * ((l : ℝ) - c)) ≤ 3 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul_of_nonneg_left h2 hγ.le).trans hsmallN)).trans_eq (Real.rpow_one _)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Annealed.sigmaBar M c).2.le)
    linarith only [h4]
  have Hη : ∀ η : ℝ, 0 < η → _ := fun η hη ↦
    Hdet M ω (latticePt n i.1) z L' L γ (sigmaBar M c) 3 hγ256 hL'L hsub
      (Annealed.sigmaBar M c).2 (by norm_num) hσ f g₀ (𝔡 + η) (by linarith only [h𝔡, hη])
      (hosc.trans (by linarith only [hη])) hsol fun x l hxl hl ↦ (hsize x l hxl hl).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hη])
          (by positivity)))
  constructor
  · intro l hl
    have hK : 0 ≤ Cd * 3 * (1 + S) ^ 6 * (1 + Tr) := by positivity
    have h1 := descent_limit hK fun η hη ↦ (Hη η hη).1 l hl.1 hl.2
    have hY : Yflat ω = ENNReal.ofReal (Cd * 3 * (1 + S) ^ 6 * (1 + Tr)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hS0,
        ENNReal.ofReal_add zero_le_one hTr0, ENNReal.ofReal_one, mul_assoc]
      simp only [hYflat, hεS, hTω]
    rw [hY, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal h1
  · have hθpow : 0 ≤ θ ^ (L - L') := (zpow_pos hθ0 _).le
    have hK : 0 ≤ Cd * (θ ^ (L - L') + W + Tr) :=
      mul_nonneg hCd0 (add_nonneg (add_nonneg hθpow hW0) hTr0)
    have h1 := descent_limit hK fun η hη ↦ (Hη η hη).2
    have hdecay : θ ^ (L - L') ≤ Real.sqrt γ := by
      have h2 : θ ^ (L - L') ≤ θ ^ (h : ℤ) := zpow_le_zpow_right_of_le_one₀ hθ0 hθ1.le hhL
      have h3 : θ ^ (h : ℤ) = ((3 : ℝ) ^ (-(h : ℝ))) ^ (4 / 5 : ℝ) := by
        rw [zpow_natCast, hθ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
        (AnomalousScaling.Range.three_rpow_neg_block_length_le hγ hγ1 hh) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
      rw [← Real.rpow_mul hγ.le] at h4
      rw [Real.sqrt_eq_rpow]
      refine h2.trans (h3.le.trans (h4.trans ?_))
      exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by linarith only [hκ.1])
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hK]
    refine mul_le_mul' ?_ le_rfl
    have hY : Ysharp ω = ENNReal.ofReal (Cd * (W + Tr)) := by
      rw [ENNReal.ofReal_mul hCd0, ENNReal.ofReal_add hW0 hTr0]
      simp only [hYsharp, hεW, hTω]
    rw [hY, add_assoc, mul_add]
    refine (ENNReal.ofReal_add_le).trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul hCdC hdecay hθpow (hCd0.trans hCdC)

end AnomalousScaling.TwoLevel
