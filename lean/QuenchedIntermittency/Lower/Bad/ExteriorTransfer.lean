module

public import QuenchedIntermittency.Lower.Bad.AnnularTransfer
public import QuenchedIntermittency.Lower.Cells.Good
import QuenchedIntermittency.Lower.Bad.FarOscillation
import QuenchedIntermittency.Lower.Bad.MomentTransfer
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.Box

/-! # The exterior energy implies (B1)

The normalized oscillation on each far window is bounded by the square
root of the exterior energy density (`sections/05-lower.tex:34`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- On the full-measure depth event, the tests on the replacement field imply
(B1) for the original field, at the stated tolerance for the replacement depth. -/
theorem qilowB_bottomOne_exterior_of_one_le (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg Cα γSS D : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧ 1 ≤ Cα ∧ 0 < γSS ∧
      γSS ≤ 1 / 32 ∧ Cα * Real.sqrt γSS ≤ 1 / 8 ∧ 0 < D ∧
      ∀ γ ≤ γSS, ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar),
        ∀ α : ℝ, 7 / 8 ≤ α → α ≤ 1 - Cα * Real.sqrt γ →
        ∀ (l : ℤ) (zQ : Fin d → ℤ),
        let x := latticePt l zQ
        let X := literalCutoffDepth (ivbridge_shellLaw M hM hcstar) ⟨M.nu, M.nu_pos⟩ C1 α kC (l + 2) x
        Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {η | j ≤ X η} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ η ∂M.P.toMeasure, ∀ (ω : ℤ → ShellField d) (xs : Vec d) (i : ℤ)
          (uJ : Fin d → ℤ) (C₃ : ℝ),
          xs ∈ cube x (l + 1) → cube xs (i + 2) ⊆ cube x (l + 2) →
          (X η : ℤ) ≤ l - i →
          (∀ u ∈ lowFarIndex l zQ uJ,
            (lowWindow l u).carrier ⊆ cube x (l + 2) \ cube xs (i + 2)) →
          Set.EqOn (coeffField M.nu (l + 2) ω) (coeffField M.nu (l + 2) η)
            (cube x (l + 2) \ cube xs i) →
          (∀ u ∈ lowFarIndex l zQ uJ, Set.EqOn (coeffField M.nu (l + 2) ω)
            (coeffField M.nu (l + 2) η) (lowWindow l u).carrier) →
          0 ≤ C₃ →
          qiresampleZ M (l + 2) (l + 2) (N := 0) (fun _ ↦ x) η ≤ C₃ →
          qiresampleZ M (i - 2) (l + 2)
            (fun k : Fin (exjN d + 1) ↦ exreplCentre xs i (exjIdx k)) ω ≤ C₃ →
          (∀ u ∈ lowFarIndex l zQ uJ,
            qiresampleZ M (l - 3) (l + 2) (N := 0) (fun _ ↦ (lowWindow l u).centre) ω ≤ C₃) →
          sigmaBar M (l + 2) ≤ 3 * sigmaBar M (l - 3) →
          ∀ (e' : Vec d) {p : ℝ}, 1 ≤ p → ∀ {n : ℤ}, ∀ (hn : n + 5 ≤ l),
          ∀ (cw Cδ K2 : ℝ), 0 < cw → 0 ≤ K2 →
          Real.sqrt d * K2 * (D * C₃ ^ 4 * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((l - i : ℤ) : ℝ))) ≤ cw / 4 →
          LowBottomOne M η e' p n cw l (by omega) zQ uJ →
          LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ →
          LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ := by
  obtain ⟨kC, C1, Creg, Cα, γSS, C, hkC, hC1, hreg, hCα, hγ, hγ₁, hγ₂, hC, HC⟩ :=
    qilowB_annular_energy hd hcstar
  obtain ⟨A, hA, HA⟩ := qilowB_far_oscillation (d := d)
  let F : ℝ := (3 : ℝ) ^ (5 * d : ℝ)
  let D := Real.sqrt (A * C * (3 * F))
  have hD : 0 < D := Real.sqrt_pos.2 (by dsimp only [F]; positivity)
  refine ⟨kC, C1, Creg, Cα, γSS, D, hkC, hC1, hreg, hCα, hγ, hγ₁, hγ₂, hD, ?_⟩
  intro γ hγM M hM α hα hα' l zQ x X
  obtain ⟨hm, htail, H⟩ := HC γ hγM M hM α (by linarith) hα' x (l + 2)
  refine ⟨hm, htail, ?_⟩
  filter_upwards [H] with η hη
  intro ω xs i uJ C₃ hxs hU hX hfar hag hfarAgree hC₃ htop hann hfarZ hσ e' p hp n hn cw Cδ K2
    hcw hK2 hsmall hB1 hB2
  let j := ((l - i : ℤ) : ℝ)
  have hj : 0 ≤ j := Int.cast_nonneg (by omega)
  let r : ℝ := (3 : ℝ) ^ (-(7 / 8 : ℝ) * j)
  let U := cube x (l + 2)
  let S := U \ cube xs (i + 2)
  have hdecay : (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * j) ≤ r ^ 2 := by
    rw [show r ^ 2 = (3 : ℝ) ^ (-(7 / 4 : ℝ) * j) by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hα, hd']) hj)
  refine qilowB_bottomOne_transfer_of_one_le M e' hp hn zQ uJ hcw hK2
    (show 0 ≤ D * C₃ ^ 4 * r by positivity) hsmall hB1 hB2 ?_
  intro ζ hζ
  have hxs' : xs ∈ cube x (l + 2 - 1) := by rwa [show l + 2 - 1 = l + 1 by omega]
  have hX' : (X η : ℤ) ≤ l + 2 - i - 2 := by omega
  obtain ⟨u, v, hu, hv, hug, hvg, hInt, hE⟩ :=
    hη ω ζ xs i C₃ hxs' hU hX' hζ hag htop hann
  rw [show l + 2 - i - 2 = l - i by omega] at hE
  refine ⟨u, v, hug, hvg, fun k hk ↦ ?_⟩
  let W := lowWindow l k
  obtain ⟨w, hw, hwg, hsize⟩ := HA M (l + 2) ω η U S u v hu hv hInt l k Cδ C₃
    (hfar k hk) ((hfar k hk).trans Set.sdiff_subset) (hfarAgree k hk) (hfarZ k hk)
  refine ⟨w, hw, hwg, hsize.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  let V := (volume W.carrier).toReal
  let σ := sigmaBar M (l - 3)
  have hσpos : 0 < σ := (Annealed.sigmaBar M (l - 3)).2
  have hVm : W.carrier = cube W.centre (l - 3) := compare_rotCube_one _ _
  have hV : 0 < V := by
    rw [show V = (volume W.carrier).toReal from rfl, hVm, TwoLevel.chain_volume_cube]
    positivity
  have hvol : (3 : ℝ) ^ ((d : ℝ) * (l + 2 : ℤ)) = F * V := by
    rw [show V = (volume W.carrier).toReal from rfl, hVm, TwoLevel.chain_volume_cube,
      ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    congr 1
    ring
  have hbound : (∫ y in S, M.nu * vecNormSq ((u - v).grad y)) ≤
      C * C₃ ^ 6 * r ^ 2 * (F * V) * (3 * σ) := by
    rw [hvol] at hE
    refine hE.trans (mul_le_mul ?_ hσ (Annealed.sigmaBar M (l + 2)).2.le (by dsimp only [F]; positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
      (by dsimp only [F]; positivity)
  have hsq : A * C₃ ^ 2 * (∫ y in S, M.nu * vecNormSq ((u - v).grad y)) / (V * σ) ≤
      (D * C₃ ^ 4 * r) ^ 2 := by
    apply (div_le_iff₀ (mul_pos hV hσpos)).2
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
    dsimp only [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by dsimp only [F]; positivity)]
    ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- On the full-measure depth event, the tests on the replacement field imply
(B1) for the original field, at the stated tolerance for the replacement depth. -/
theorem qilowB_bottomOne_exterior (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg Cα γSS D : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧ 1 ≤ Cα ∧ 0 < γSS ∧
      γSS ≤ 1 / 32 ∧ Cα * Real.sqrt γSS ≤ 1 / 8 ∧ 0 < D ∧
      ∀ γ ≤ γSS, ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar),
        ∀ α : ℝ, 7 / 8 ≤ α → α ≤ 1 - Cα * Real.sqrt γ →
        ∀ (l : ℤ) (zQ : Fin d → ℤ),
        let x := latticePt l zQ
        let X := literalCutoffDepth (ivbridge_shellLaw M hM hcstar) ⟨M.nu, M.nu_pos⟩ C1 α kC (l + 2) x
        Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {η | j ≤ X η} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ η ∂M.P.toMeasure, ∀ (ω : ℤ → ShellField d) (xs : Vec d) (i : ℤ)
          (uJ : Fin d → ℤ) (C₃ : ℝ),
          xs ∈ cube x (l + 1) → cube xs (i + 2) ⊆ cube x (l + 2) →
          (X η : ℤ) ≤ l - i →
          (∀ u ∈ lowFarIndex l zQ uJ,
            (lowWindow l u).carrier ⊆ cube x (l + 2) \ cube xs (i + 2)) →
          Set.EqOn (coeffField M.nu (l + 2) ω) (coeffField M.nu (l + 2) η)
            (cube x (l + 2) \ cube xs i) →
          (∀ u ∈ lowFarIndex l zQ uJ, Set.EqOn (coeffField M.nu (l + 2) ω)
            (coeffField M.nu (l + 2) η) (lowWindow l u).carrier) →
          0 ≤ C₃ →
          qiresampleZ M (l + 2) (l + 2) (N := 0) (fun _ ↦ x) η ≤ C₃ →
          qiresampleZ M (i - 2) (l + 2)
            (fun k : Fin (exjN d + 1) ↦ exreplCentre xs i (exjIdx k)) ω ≤ C₃ →
          (∀ u ∈ lowFarIndex l zQ uJ,
            qiresampleZ M (l - 3) (l + 2) (N := 0) (fun _ ↦ (lowWindow l u).centre) ω ≤ C₃) →
          sigmaBar M (l + 2) ≤ 3 * sigmaBar M (l - 3) →
          ∀ (e' : Vec d) {p : ℝ}, 2 ≤ p → ∀ {n : ℤ}, ∀ (hn : n + 5 ≤ l),
          ∀ (cw Cδ K2 : ℝ), 0 < cw → 0 ≤ K2 →
          Real.sqrt d * K2 * (D * C₃ ^ 4 * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((l - i : ℤ) : ℝ))) ≤ cw / 4 →
          LowBottomOne M η e' p n cw l (by omega) zQ uJ →
          LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ →
          LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ := by
  obtain ⟨kC, C1, Creg, Cα, Γ, D, hkC, h₁, hr, hα, hΓ, hΓ', hΓα, hD, H⟩ :=
    qilowB_bottomOne_exterior_of_one_le hd hcstar
  refine ⟨kC, C1, Creg, Cα, Γ, D, hkC, h₁, hr, hα, hΓ, hΓ', hΓα, hD,
    fun γ hγ M hM α ha ha' l z ↦ ?_⟩
  let tests := H γ hγ M hM α ha ha' l z
  exact ⟨tests.1, tests.2.1, tests.2.2.mono fun _ transfer ω xs i uJ C₃ hxs hU hX hfar hag
    hfarAgree hC₃ htop hann hfarZ hσ e' p hp ↦
      transfer ω xs i uJ C₃ hxs hU hX hfar hag hfarAgree hC₃ htop hann hfarZ hσ e'
        ((by norm_num : (1 : ℝ) ≤ 2).trans hp)⟩

end QuenchedIntermittency
