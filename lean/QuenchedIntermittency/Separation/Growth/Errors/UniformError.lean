module

public import QuenchedIntermittency.Separation.Growth.Errors.Prefix
import QuenchedIntermittency.Separation.Growth.Errors.Perturbation
import QuenchedIntermittency.Separation.Growth.Errors.Tail
import QuenchedIntermittency.Separation.Background.Errors.Event
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Weighted.TransferB.Fields
import Mathlib.Data.Finset.Max

/-! # The uniform error bound in (e.sep.sums) -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

private theorem qigrowA_restore_bound (hd : 2 ≤ d) {cstar C_f : ℝ} (hcstar : 0 < cstar)
    (hCf : 0 < C_f) (A : ℕ) :
    ∃ C P γ₀ : ℝ, 0 < C ∧ 0 < P ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ K ≥ 0, ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      ∀ (ω : ℤ → ShellField d) (m r : ℤ) (I J : Finset ℤ), Disjoint I J →
      (∀ k ∈ I, k ≤ r) → (∀ k ∈ J, r - A ≤ k) → ((J.filter (· ≤ r)).card ≤ 1) →
      let X := K * Real.sqrt γ
      let E := qigrowA_prefixError M ω m r γ f K I
      E + P * X ≤ 1 → qigrowA_error M ω m r γ f K (I ∪ J) ≤ C * (E + P * X) := by
  obtain ⟨C, hC, hPert⟩ := qigrowA_perturbation d hd
  obtain ⟨L, γ₀, hL, hγ₀, hTail⟩ := qigrowA_tail_budget d hcstar hCf
  let R := (3 : ℝ) ^ (2 * (A : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos three_pos _
  refine ⟨C, L * R + L, γ₀, hC, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ K hK f hf ω m r I J hIJ hI hJ hCard X E hsmall
  let W := cube (0 : Vec d) r
  let σ := sigmaBar M r
  let a := fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K I x
  let F := qigrowA_shiftSum γ f K J
  let H := volumeAverageMat W (qigrowA_shiftSum γ f K (J.filter (· ≤ r)))
  have hσ : 0 < σ := (Annealed.sigmaBar M r).2
  obtain ⟨ha, haF, hF, _⟩ := qigrowA_partition_fields M ω m r γ f K hIJ
  have ht := hTail γ M hM hγ K hK f hf J r
  have hX : 0 ≤ X := mul_nonneg hK (Real.sqrt_nonneg _)
  have hDer : (skewSize σ r W F).toReal ≤ L * X * R := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have h := ht.1 (r - A) A (by omega) hJ
    have hr : ((r - (A : ℤ) : ℤ) : ℝ) - r ≤ 0 := by push_cast; simp
    simpa only [max_eq_right hr, zero_div, sub_zero, X, R] using h
  have hconv : Convex ℝ W := (compare_cube_domain 0 r).1.2.2
  have hH : matTranspose H = -H := Weighted.matTranspose_volumeAverageMat_of_skew
    (cube_isDomain (0 : Vec d) r).1.measurableSet
    (LocalStability.locEst_isSkewW2Infty_sum _ _ hconv (cube_isDomain (0 : Vec d) r).2.1).1.1
  have hMean : σ⁻¹ * matrixOperatorNorm H ≤ L * X := by
    by_cases hn : (J.filter (· ≤ r)).Nonempty
    · obtain ⟨k, hk⟩ := hn
      have hks : J.filter (· ≤ r) = {k} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp ↦ Finset.card_le_one.mp hCard p hp k hk, fun hp ↦ hp.symm ▸ hk⟩
      have ⟨hkJ, hkr⟩ := Finset.mem_filter.mp hk
      have hEq : qigrowA_shiftSum γ f K (J.filter (· ≤ r)) =
          fun x ↦ qicm_shellShift γ f K J k x := by
        funext x
        rw [hks, qigrowA_shiftSum, Finset.sum_singleton, qicm_shellShift_apply,
          qicm_shellShift_apply, ite_eq_left (Finset.mem_singleton_self _), ite_eq_left hkJ]
      change σ⁻¹ * matrixOperatorNorm (volumeAverageMat W (qigrowA_shiftSum γ f K (J.filter (· ≤ r)))) ≤ _
      rw [hEq]
      exact ht.2 k hkJ hkr
    · have hJ₀ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hzero : H = 0 := by
        ext i j
        simp only [H, hJ₀, qigrowA_shiftSum, Finset.sum_empty, volumeAverageMat,
          volumeAverage, Matrix.zero_apply, integral_zero, mul_zero]
      rw [hzero, matrixOperatorNorm_zero, mul_zero]
      positivity
  have hupper : (I ∪ J).filter (r < ·) = J.filter (r < ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hk, hkr⟩ ↦ ⟨hk.resolve_left fun hi ↦ (not_lt_of_ge (hI k hi)) hkr, hkr⟩,
      fun ⟨hk, hkr⟩ ↦ ⟨Or.inr hk, hkr⟩⟩
  have havg (P : Finset ℤ) (hPJ : P ⊆ J) (i j : Fin d) :
      volumeAverageMat W (qigrowA_shiftSum γ f K P) i j =
        ∑ k ∈ P, volumeAverage W (fun x ↦ qicm_shellShift γ f K J k x i j) := by
    simp only [volumeAverageMat, qigrowA_shiftSum, Matrix.sum_apply, volumeAverage]
    have he (x : Vec d) : (∑ k ∈ P, qicm_shellShift γ f K P k x i j) =
        ∑ k ∈ P, qicm_shellShift γ f K J k x i j := by
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [qicm_shellShift_apply, qicm_shellShift_apply, ite_eq_left hk, ite_eq_left (hPJ hk)]
    simp_rw [he]
    have hi (k : ℤ) : IntegrableOn (fun x ↦ qicm_shellShift γ f K J k x i j) W :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integrable_comp
        (integrableOn_shell (qicm_shellShift γ f K J k) 0 r)
    rw [integral_finsetSum P (fun k _ ↦ hi k), Finset.mul_sum]
  have hsplit : volumeAverageMat W F =
      H + volumeAverageMat W (qigrowA_shiftSum γ f K (J.filter (r < ·))) := by
    ext i j
    rw [Matrix.add_apply, show F = qigrowA_shiftSum γ f K J from rfl, havg _ (Finset.Subset.refl _),
      show H = volumeAverageMat W (qigrowA_shiftSum γ f K (J.filter (· ≤ r))) from rfl,
      havg _ (Finset.filter_subset _ _), havg _ (Finset.filter_subset _ _)]
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not J (· ≤ r)
      (fun k ↦ volumeAverage W (fun x ↦ qicm_shellShift γ f K J k x i j))).symm
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hcost : L * X * R + L * X = (L * R + L) * X := by ring
  have h := hPert 0 r σ hσ a F H ha haF hF hH
    (by change E + (skewSize σ r W F).toReal ≤ 1; linarith only [hsmall, hDer, hcost, mul_nonneg hL.le hX])
    (by linarith only [hsmall, hE, hMean, hcost, mul_nonneg (mul_nonneg hL.le hX) hR.le])
  unfold qigrowA_error
  rw [hupper, qigrowA_union_shift hIJ]
  have heq : (fun x ↦ qibTilde M.nu ω m r x +
      (qigrowA_shiftSum γ f K I x + F x) -
        volumeAverageMat W (qigrowA_shiftSum γ f K (J.filter (r < ·)))) =
      fun x ↦ a x + (F x - volumeAverageMat W F) + H := by
    funext x
    rw [hsplit]
    dsimp only [a]
    abel
  rw [heq]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  change E + (skewSize σ r W F).toReal + σ⁻¹ * matrixOperatorNorm H ≤ _
  linarith only [hDer, hMean, hcost]

/-- Uniform bound for the full centered error in (e.sep.sums). The coefficient
of the shift amplitude is fixed before the observation length and spacing. -/
theorem qigrowA_uniform_error (hd : 2 ≤ d) {cstar C_f : ℝ} (hcstar : 0 < cstar)
    (hCf : 0 < C_f) (T : ℝ) (hT : 1 ≤ T) (A : ℕ) :
    ∃ Cabs Cshift : ℝ, 0 < Cabs ∧ 0 < Cshift ∧
      ∀ Ds : ℤ, 0 < Ds → Cabs * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 / 4 →
      ∃ C_D Kmin γ₀ δ : ℝ, 0 < C_D ∧ 0 < Kmin ∧ 0 < γ₀ ∧ 0 < δ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ K ≥ Kmin, K * Real.sqrt γ ≤ δ →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (n m Ls r₀ : ℤ), (A : ℤ) ≤ Ls → r₀ + 2 ≤ A →
      Ls + 2 ≤ Ds → Ls + 2 + Ds ≤ m - n →
      (∀ i ≤ m + qibDs d, QibYBound M ω T n i) →
      ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
      ∀ r, n ≤ r → r ≤ m →
        qigrowA_error M ω m r γ f K (qigrowA_prefix n m Ls Ds (qigrowA_count n m Ls Ds)) ≤
          C_D * Real.sqrt γ + Cshift * (K * Real.sqrt γ) := by
  obtain ⟨Cabs, C₀, C₁, hAbs, _, h₁, hPrefix⟩ := qigrowA_prefix_bounds hd hcstar hCf T hT A
  obtain ⟨C, P, γu, hC, hP, hγu, hRestore⟩ := qigrowA_restore_bound hd hcstar hCf A
  obtain ⟨B, γb, hB, hγb, hBack⟩ := qibackA_event d hd cstar hcstar T hT
  refine ⟨Cabs, C * (C₁ + P), hAbs, by positivity, ?_⟩
  intro Ds hDs habs
  obtain ⟨D, K₀, γp, δp, hD, hK₀, hγp, hδp, hPrefix⟩ := hPrefix Ds hDs habs
  let L := max B D
  let Q := L + C₁ + P
  have hL : 0 < L := zero_lt_one.trans_le (hB.trans (le_max_left ..))
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨C * L, max 1 K₀, min γp (min γu γb), min δp Q⁻¹, mul_pos hC hL,
    hK₀.trans_le (le_max_right ..), lt_min hγp (lt_min hγu hγb), lt_min hδp (inv_pos.mpr hQ), ?_⟩
  intro γ M hM hγ K hK hδ ω hω n m Ls r₀ hA hsupport hspace hdepth hY f hf hsupp r hnr hrm
  let X := K * Real.sqrt γ
  have hK₁ : 1 ≤ K := (le_max_left ..).trans hK
  have hX : 0 ≤ X := mul_nonneg (zero_le_one.trans hK₁) (Real.sqrt_nonneg _)
  have hγ' := le_min_iff.mp hγ
  have hγ'' := le_min_iff.mp hγ'.2
  have hp := (hPrefix γ M hM hγ'.1 K ((le_max_right ..).trans hK)
    (hδ.trans (min_le_left ..)) ω hω n m Ls r₀ hA hsupport hdepth hY f hf hsupp).1
  let S := qigrowA_count n m Ls Ds
  let k := qigrowA_index n m Ls Ds
  let i (p : ℤ) := k p + A
  have hmono : StrictMono k := qigrowA_index_strictMono n m Ls hDs
  obtain ⟨hS, _, _, hm⟩ := qigrowA_endpoints hDs hdepth
  change 1 ≤ S at hS
  change k S + Ls + 2 = m at hm
  let cand := (Finset.Icc 0 S).filter (fun p ↦ p = 0 ∨ i p ≤ r)
  have hzero : (0 : ℤ) ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image cand id ⟨0, hzero⟩
  obtain ⟨hjrange, hjr⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj₀, hjS⟩ := Finset.mem_Icc.mp hjrange
  have hnext (hp : j < S) : r < i (j + 1) := by
    by_contra! h
    have h' := hmax (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr h⟩)
    change j + 1 ≤ j at h'
    omega
  have hstep (p : ℤ) : k (p + 1) = k p + Ds := qigrowA_index_succ n m Ls Ds p
  let I := qigrowA_prefix n m Ls Ds j
  let J := (Finset.Icc (j + 1) S).image k
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p', hp', he⟩ := Finset.mem_image.mp hq'
    have hpp := hmono.injective he
    have := (Finset.mem_Icc.mp hp).2
    have := (Finset.mem_Icc.mp hp').1
    omega
  have hunion : I ∪ J = qigrowA_prefix n m Ls Ds S := by
    dsimp only [I, J, qigrowA_prefix, k]
    rw [← Finset.image_union]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hI : ∀ q ∈ I, q ≤ r := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp₀, hpj⟩ := Finset.mem_Icc.mp hp
    change k p ≤ r
    have hkam := hmono.monotone hpj
    rcases hjr with h | h
    · omega
    · dsimp only [i] at h
      have := Int.natCast_nonneg A
      omega
  have hJ : ∀ q ∈ J, r - A ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp₀, hpS⟩ := Finset.mem_Icc.mp hp
    have hk := hmono.monotone hp₀
    have h := hnext (by omega)
    dsimp only [i] at h
    omega
  have hsingle (q : ℤ) (hq : q ∈ J.filter (· ≤ r)) : q = k (j + 1) := by
    obtain ⟨hJq, hqr⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hJq
    obtain ⟨hp₀, hpS⟩ := Finset.mem_Icc.mp hp
    have h := hnext (by omega)
    dsimp only [i] at h
    suffices p = j + 1 by rw [this]
    by_contra hne
    have hk := hmono.monotone (show j + 1 + 1 ≤ p by omega)
    rw [hstep] at hk
    omega
  have hCard := Finset.card_le_one.mpr (fun q hq p hp ↦ (hsingle q hq).trans (hsingle p hp).symm)
  have hE : qigrowA_prefixError M ω m r γ f K I ≤ L * Real.sqrt γ + C₁ * X := by
    by_cases hjz : j = 0
    · have hI₀ : I = ∅ := by simp [I, qigrowA_prefix, hjz]
      rw [hI₀, qigrowA_prefixError_empty]
      have h := (hBack γ M hM hγ''.2 ω hω n m (hnr.trans hrm) hY).1 r hnr hrm
      exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left B D) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg h₁.le hX)))
    · have hir := hjr.resolve_left hjz
      have hgap : r ≤ i j + 2 * Ds := by
        rcases lt_or_eq_of_le hjS with h | rfl
        · have hs := hnext h
          dsimp only [i] at hs ⊢
          rw [hstep] at hs
          omega
        · dsimp only [i]
          have := Int.natCast_nonneg A
          omega
      have h := (hp j (by omega) hjS).2 r hir hrm hgap
      have hw : (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i j)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr (Int.cast_le.mpr hir)))
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right B D) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₁.le hw) hX))
  have hs : Q * X ≤ 1 := (mul_le_mul_of_nonneg_left (hδ.trans (min_le_right ..)) hQ.le).trans_eq
    (mul_inv_cancel₀ hQ.ne')
  have hLX : L * Real.sqrt γ ≤ L * X :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) hK₁) hL.le
  have hbudget : qigrowA_prefixError M ω m r γ f K I + P * X ≤ 1 := by
    dsimp only [Q] at hs
    linarith only [hE, hLX, hs]
  rw [← hunion]
  change _ ≤ C * L * Real.sqrt γ + C * (C₁ + P) * X
  calc
    _ ≤ C * (qigrowA_prefixError M ω m r γ f K I + P * X) :=
      hRestore γ M hM hγ''.1 K (zero_le_one.trans hK₁) f hf ω m r I J hIJ hI hJ hCard hbudget
    _ ≤ C * (L * Real.sqrt γ + C₁ * X + P * X) :=
      mul_le_mul_of_nonneg_left (add_le_add hE (le_refl (P * X))) hC.le
    _ = _ := by ring

end QuenchedIntermittency.Separation
