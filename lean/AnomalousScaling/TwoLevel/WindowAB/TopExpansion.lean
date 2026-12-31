module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.WindowAB.Top
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# Admissible majorant for the whole-domain affine defect

AZ Lemma 9.5(a) (09:273–275). The linear and quadratic terms of the majorant
are expanded at the same root. Their degrees are at most three and six.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

private theorem windowAB_quadraticExpansion {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside ce error Y) (hE : ∀ j, (E.index j).Admissible 3 0)
    {K G a : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ L : Expansion (ι ⊕ (ι × ι)) μ outside ce error
        (fun ω ↦ ENNReal.ofReal K * (Y ω + 2 * (Y ω * Y ω))),
      (∀ j, (L.index j).Admissible 6 0) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
        E.norm CX rad q ≤ ENNReal.ofReal (G * a) →
        E.norm CX rad (2 * q) ≤ ENNReal.ofReal (G * a) →
        L.norm CX rad q ≤ ENNReal.ofReal (K * (G + 2 * G ^ 2) * a) := by
  let F := E.mul E le_rfl le_rfl
  let J := F.mulOutside (Z := fun _ ↦ (2 : ℝ≥0∞)) measurable_const
  let L := (E.add J).mulOutside (Z := fun _ ↦ ENNReal.ofReal K) measurable_const
  have hF (j : ι × ι) : (F.index j).Admissible 6 0 :=
    E.admissible_mul E le_rfl le_rfl (add_le_add (hE j.1).1 (hE j.2).1)
      (add_le_add (hE j.1).2.1 (hE j.2).2.1) (hE j.1).2.2 (hE j.2).2.2
  refine ⟨L, E.admissible_add J (fun i ↦ ⟨(hE i).1.trans (by decide), (hE i).2⟩) hF, ?_⟩
  intro CX rad q hq hqt hq1 hq2
  have hmul := (E.norm_mul_le E le_rfl le_rfl hout CX rad hq hqt).trans (mul_le_mul' hq2 hq2)
  have hJ := (F.norm_mulOutside_const_le hout 2 CX rad q).trans (mul_le_mul' le_rfl hmul)
  have hL := (E.add J).norm_mulOutside_const_le hout (ENNReal.ofReal K) CX rad q
  rw [E.norm_add J] at hL
  refine hL.trans ((mul_le_mul' le_rfl (add_le_add hq1 hJ)).trans ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg hG ha), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have hprod := mul_nonneg (mul_nonneg hK (sq_nonneg G)) (mul_nonneg ha (sub_nonneg.2 ha1))
  nlinarith only [hprod]

private theorem windowAB_top_norm_bound {CA p γ Q r : ℝ} (hCA : 0 ≤ CA) (hp : 0 ≤ p)
    (hγ : 0 ≤ γ) (hQ : 1 ≤ Q) (hr : r ≤ 2 * (Q * p)) :
    CA * Real.sqrt (max p r * γ) ≤
      (CA * Real.sqrt (2 * Q)) * Real.sqrt (p * γ) := by
  have h2Q : 1 ≤ 2 * Q := by linarith only [hQ]
  have hmax : max p r ≤ (2 * Q) * p :=
    max_le (le_mul_of_one_le_left hp h2Q) (hr.trans_eq (by ring))
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax hγ)
  rw [mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * Q)] at hsqrt
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsqrt hCA

private theorem windowAB_admissibility {d : ℕ} [NeZero d] (M : ABKModel d)
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {s₀ rs Ct p γ : ℝ} (hγ : M.gamma = γ) {D aStar : ℕ} (hD : 96 ≤ D)
    {ι : Type} [Countable ι] {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hY : Measurable Y) (E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y)
    (hE : ∀ j, (E.index j).Admissible 3 0)
    {K G a R : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hR : 0 ≤ R)
    (Hnorm : ∀ r : ℝ, 1 ≤ r → r ≤ 2 * R →
      E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal r) ≤ ENNReal.ofReal (G * a)) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar
      (fun ω ↦ ENNReal.ofReal K * (Y ω + 2 * (Y ω * Y ω)))
      (fun q ↦ if q ∈ Set.Icc 1 (ENNReal.ofReal R) then
        ENNReal.ofReal (K * (G + 2 * G ^ 2) * a) else ⊤) := by
  obtain ⟨L, hL6, hLnorm⟩ := windowAB_quadraticExpansion (outsideSigma_le_completedSigma M V)
    E hE hK hG ha ha1
  refine ⟨(measurable_const.mul (hY.add (measurable_const.mul (hY.mul hY)))).aemeasurable, ?_⟩
  rw [hγ]
  refine ⟨ι ⊕ (ι × ι), inferInstance, L, fun j ↦ ?_, fun j ↦ ?_, fun q ↦ ?_⟩
  · exact ⟨(hL6 j).1.trans ((by decide : 6 ≤ 96).trans hD),
      (hL6 j).2.1.trans (Nat.zero_le _), (hL6 j).2.2⟩
  · have H := L.admissible_power hL6 15 j
    exact ⟨H.1.trans hD, H.2.1.trans (Nat.zero_le _), H.2.2⟩
  · dsimp only
    split_ifs with hq
    · have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
      have hqr : 1 ≤ q.toReal := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hqt hq.1
      have hqu : q.toReal ≤ R := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2).trans_eq
        (ENNReal.toReal_ofReal hR)
      have hq1 := Hnorm q.toReal hqr (by linarith only [hqu, hR])
      have hq2 := Hnorm (2 * q.toReal) (by linarith only [hqr]) (by linarith only [hqu])
      rw [ENNReal.ofReal_toReal hqt] at hq1
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal hqt] at hq2
      exact hLnorm CX (radiusProfile Ct p γ rs) q hq.1 hqt hq1 hq2
    · exact le_top

/-- Part (a) of the affine window estimate, with the root norm at every real
order in `[1,Qp]` for fixed `Q ≥ 1`. -/
theorem exists_two_window_top (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct Q : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) (hQ : 1 ≤ Q) :
    ∃ C c₀ : ℝ, 0 < C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (z : Vec d) (m c' : ℤ), c' < m → m - c' ≤ (Nstar : ℤ) * h →
            (∃ j : Fin d → ℤ, z = (3 : ℝ) ^ (c' - 2) • fun a ↦ (j a : ℝ)) →
            ∃ χ : (ℤ → ShellField d) → ℝ≥0∞,
              (∀ ω, χ ω ≠ ⊤) ∧
              (∀ (ω : ℤ → ShellField d) (e : Vec d), vecNorm e = 1 →
                ∀ u : H1Function (cube z m),
                IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
                (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
                  fun x ↦ u.toFun x - vecDot e x) →
                ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m)
                  (fun x ↦ u.toFun x - vecDot e x)) ≤ χ ω) ∧
              ∀ (V : Window d), V.scale = c' → (V.rot : Mat d) = 1 →
                ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
                ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 96 ≤ D →
                IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar χ
                  (fun q ↦ if q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p)) then
                    ENNReal.ofReal (C * Real.sqrt (p * γ)) else ⊤) := by
  obtain ⟨K, hK, Htop⟩ := exists_two_window_top_defect d hd
  obtain ⟨CA, cA, hCA, hcA, HA⟩ := exists_two_window_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  let G := CA * Real.sqrt (2 * Q)
  have hG : 0 < G := by dsimp only [G]; positivity
  let C := K * (G + 2 * G ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨δ, hδ, _, Hδ⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0
    (a := 1 / 2) (by norm_num) 2 (show 0 < cA / (2 * Q) from div_pos hcA.1 (by positivity))
  refine ⟨C, cA, hC, hcA, fun c hc ↦ ?_⟩
  obtain ⟨γA, hγA, HA⟩ := HA c hc
  refine ⟨min γA δ, ⟨lt_min hγA.1 hδ, (min_le_left _ _).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs z m c' hcm hspan hz
  have hγ : 0 < γ := hr.1
  have hγA' : γ ≤ γA := hr.2.1.trans (min_le_left _ _)
  have hγ256 := hγA'.trans hγA.2
  have hγone : γ ≤ 1 := hγ256.trans (by norm_num)
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hκ0 : 0 < κ := (by norm_num : (0 : ℝ) < 2 / 3).trans hκ.1
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (by unfold blockLength; exact Int.ceil_nonneg (by positivity))
  have h4 := Range.four_le_block_length hγ hγ256 hκ.1 hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : 0 < h := by omega
  have hsmall := (Hδ γ hγ (hr.2.1.trans (min_le_right _ _)) h hh).2
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmall
  have hrange : p ^ 2 * γ * (h : ℝ) ≤ c ^ 2 := by
    have hpbound := hr.2.2.2
    change p ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2) : ℝ) at hpbound
    rw [← hh, Int.cast_natCast, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))] at hpbound
    have hs := pow_le_pow_left₀ (show 0 ≤ p * Real.sqrt (γ * (h : ℝ)) by positivity) hpbound 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hs
    exact hs
  have hpγ := Range.mul_gamma_le_range hγ.le hh0 hc.1.le (hc.2.trans hcA.2) hrange
  have hpγsmall : p * γ ≤ Real.sqrt γ :=
    hpγ.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      hh1 (by norm_num)))
  have hpγ1 : p * γ ≤ 1 := hpγsmall.trans (Real.sqrt_le_one.2 hγone)
  have horders : 2 * (Q * p) ≤ cA / (γ * (h : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity), show 2 * (Q * p) * (γ * (h : ℝ) ^ 2) =
      (2 * Q) * (p * γ * (h : ℝ) ^ 2) by ring]
    have h := (mul_le_mul_of_nonneg_right hpγsmall (sq_nonneg (h : ℝ))).trans hsmall
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Q)).trans_eq (by field_simp)
  let A := cubeError M (1 / 16) z m m
  let Y := fun ω ↦ ENNReal.ofReal (A ω)
  let χ := fun ω ↦ ENNReal.ofReal K * (Y ω + 2 * (Y ω * Y ω))
  have hA0 (ω) : 0 ≤ A ω := by
    dsimp only [A]
    rw [two_window_cubeError_self]
    exact homogErrorS_nonneg (by norm_num) ..
  have hχ (ω) : χ ω = ENNReal.ofReal (K * A ω * (1 + 2 * A ω)) := by
    dsimp only [χ, Y]
    rw [← ENNReal.ofReal_mul (hA0 ω), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (hA0 ω) (mul_nonneg (by norm_num) (mul_nonneg (hA0 ω) (hA0 ω))),
      ← ENNReal.ofReal_mul hK.le]
    congr 1
    ring
  have hYA : Measurable Y :=
    (two_window_cubeError_measurable M (by norm_num) z m m le_rfl).ennreal_ofReal
  refine ⟨χ, fun ω ↦ ?_, ?_, ?_⟩
  · rw [hχ]
    exact ENNReal.ofReal_ne_top
  · intro ω e he u hu hbc
    rw [hχ]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [A]
    rw [two_window_cubeError_self]
    exact Htop z m _ (coeffField_isUniformlyElliptic M.nu_pos m ω (isBox_cube z m).isBounded)
      M.nu M.nu_pos (.of_forall fun x ↦ FirstOrder.osa_symmPart_coeffField M.nu m ω x)
      (sigmaBar M m) (Annealed.sigmaBar M m).2 e he u hu hbc
  intro V hc' hR cV T hroot CX δcnt ε₀ D aStar hD
  have hspan' : m ≤ V.scale + (Nstar : ℤ) * h + 10 := by omega
  have hrA : (γ, p) ∈ admissibleRange κ c γA := ⟨hγ, hγA', hp, hr.2.2.2⟩
  obtain ⟨ι, hι, E, hE, Hnorm⟩ :=
    HA hrA M hM hrot V hR cV T hroot z m m (by rwa [hc']) (by omega) hspan' le_rfl
      (1 / 16) ⟨hs₀.2.trans (by norm_num), by norm_num⟩ CX δcnt ε₀
  apply windowAB_admissibility M hM.1 hD hYA E (fun j ↦ (hE j).1) hK.le hG.le
    (Real.sqrt_nonneg (p * γ)) (Real.sqrt_le_one.2 hpγ1) (by positivity : 0 ≤ Q * p)
  intro r hr₁ hr₂
  exact (Hnorm r ⟨hr₁, hr₂.trans horders⟩).trans (ENNReal.ofReal_le_ofReal
    (windowAB_top_norm_bound (zero_le_one.trans hCA) hp0 hγ.le hQ hr₂))

end AnomalousScaling.TwoLevel
