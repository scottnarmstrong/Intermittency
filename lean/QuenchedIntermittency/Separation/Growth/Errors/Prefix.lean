module

public import QuenchedIntermittency.Separation.Growth.Errors.Intermediate
import QuenchedIntermittency.Separation.Growth.Errors.Perturbation
import QuenchedIntermittency.Separation.Growth.Errors.Tail
import QuenchedIntermittency.Separation.Background.Errors.Event
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Weighted.TransferB.Fields
public import AnomalousScaling.Weighted.Base.ShellGauge

/-! # Absorbing the errors of consecutive active prefixes, (e.sep.Ej) -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Disjoint sets of active shells give additive shifts. -/
theorem qigrowA_union_shift {γ K : ℝ} {f : ShellField d}
    {I J : Finset ℤ} (hIJ : Disjoint I J) :
    qigrowA_shiftSum γ f K (I ∪ J) =
      fun x ↦ qigrowA_shiftSum γ f K I x + qigrowA_shiftSum γ f K J x := by
  funext x
  rw [qigrowA_shiftSum, Finset.sum_union hIJ, qigrowA_shiftSum, qigrowA_shiftSum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [qicm_shellShift_apply, ite_eq_left (Finset.mem_union_left J hj),
        qicm_shellShift_apply, ite_eq_left hj]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [qicm_shellShift_apply, ite_eq_left (Finset.mem_union_right I hj),
        qicm_shellShift_apply, ite_eq_left hj]

omit [NeZero d] in
/-- The prefix and its centered skew perturbation are both uniformly elliptic. -/
theorem qigrowA_partition_fields (M : ABKModel d) (ω : ℤ → ShellField d) (m r : ℤ)
    (γ : ℝ) (f : ShellField d) (K : ℝ) {I J : Finset ℤ} (hIJ : Disjoint I J) :
    let W := cube (0 : Vec d) r
    let a := fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K I x
    let F := qigrowA_shiftSum γ f K J
    let H := volumeAverageMat W F
    IsUniformlyElliptic W a ∧ IsUniformlyElliptic W (fun x ↦ a x + (F x - H)) ∧
      IsSkewW2Infty W F ∧ matTranspose H = -H := by
  intro W a F H
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hconv : Convex ℝ (cube (0 : Vec d) r) := compare_rotCube_one 0 r ▸
    (isOpenBoundedConvexDomain_rotCube hR 0 r).2.2
  have hF : IsSkewW2Infty W F :=
    (LocalStability.locEst_isSkewW2Infty_sum (qicm_shellShift γ f K J) J hconv
      (cube_isDomain (0 : Vec d) r).2.1).1
  have hH : matTranspose H = -H := Weighted.matTranspose_volumeAverageMat_of_skew
    (cube_isDomain (0 : Vec d) r).1.measurableSet hF.1
  have hell (L : Finset ℤ) := (compare_rotCube_one (0 : Vec d) r) ▸
    qigrowA_shifted_elliptic M.nu M.nu_pos ω r m γ f K L 1 hR 0 r
  refine ⟨hell I, ?_, hF, hH⟩
  have hb : IsUniformlyElliptic W (fun x ↦ a x + F x) := by
    simpa only [qigrowA_union_shift hIJ, a, F, add_assoc] using hell (I ∪ J)
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) r).2.1.measure_lt_top.ne
  convert hb.add_constant_skew (H := -H)
    (by change (-H).transpose = -(-H); rw [Matrix.transpose_neg]; exact congrArg Neg.neg hH) using 2
  rename_i x
  abel

private theorem qigrowA_insert_bound (hd : 2 ≤ d) {cstar C_f : ℝ}
    (hcstar : 0 < cstar) (hCf : 0 < C_f) (A : ℕ) :
    ∃ C P γ₀ : ℝ, 0 < C ∧ 0 < P ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (K : ℝ), 0 ≤ K → ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      ∀ (ω : ℤ → ShellField d) (m r k : ℤ) (I : Finset ℤ), k ∉ I →
      k ≤ r → r - k ≤ A →
      let X := K * Real.sqrt γ
      let E := qigrowA_prefixError M ω m r γ f K I
      E + P * X ≤ 1 →
      qigrowA_prefixError M ω m r γ f K (insert k I) ≤ C * (E + P * X) := by
  obtain ⟨C, hC, hAdd⟩ := qigrowA_perturbation d hd
  obtain ⟨L, γ₀, hL, hγ₀, hBudget⟩ := qigrowA_tail_budget d hcstar hCf
  let R := (3 : ℝ) ^ (2 * (A : ℝ))
  have hR₀ : 0 < R := Real.rpow_pos_of_pos three_pos _
  refine ⟨C, L * R + L, γ₀, hC, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ K hK f hf ω m r k I hk hkr hA X E hsmall
  let W := cube (0 : Vec d) r
  let σ := sigmaBar M r
  let a := fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K I x
  let F := qigrowA_shiftSum γ f K {k}
  let H := volumeAverageMat W F
  have hFdef : F = fun x ↦ qicm_shellShift γ f K {k} k x := by
    funext x
    simp only [F, qigrowA_shiftSum, Finset.sum_singleton]
  have hσ : 0 < σ := (Annealed.sigmaBar M r).2
  have hdj : Disjoint I ({k} : Finset ℤ) := by simpa [Finset.disjoint_singleton_right] using hk
  obtain ⟨ha, hb', hF, hH⟩ := qigrowA_partition_fields M ω m r γ f K hdj
  have hsum : (fun x ↦ a x + F x) =
      fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K (insert k I) x := by
    have hu : I ∪ {k} = insert k I := by rw [Finset.union_comm, Finset.singleton_union]
    rw [← hu]
    simp only [qigrowA_union_shift hdj, a, F, add_assoc]
  obtain ⟨hDer, hMean⟩ := hBudget γ M hM hγ K hK f hf {k} r
  have hDr := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ L * X * R)
    (show skewSize σ r W F ≤ ENNReal.ofReal (L * X * R) by
      simpa only [max_eq_right (sub_nonpos.mpr (Int.cast_le.mpr hkr)), zero_div, sub_zero, R] using
        hDer k A hA (by simp))
  have hM' : σ⁻¹ * matrixOperatorNorm H ≤ L * X := by
    simpa only [H, hFdef] using hMean k (Finset.mem_singleton_self _) hkr
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hX : 0 ≤ X := mul_nonneg hK (Real.sqrt_nonneg _)
  have hp : L * X * R + L * X = (L * R + L) * X := by ring
  have hs : E + (skewSize σ r W F).toReal ≤ 1 := by
    linarith only [hsmall, hDr, hp, mul_nonneg hL.le hX]
  have ht : σ⁻¹ * matrixOperatorNorm H ≤ 1 := by
    linarith only [hsmall, hE, hM', hp, mul_nonneg (mul_nonneg hL.le hX) hR₀.le]
  have he := hAdd 0 r σ hσ a F H ha hb' hF hH hs ht
  have hfield : (fun x ↦ a x + (F x - H) + H) = fun x ↦ a x + F x := by
    funext x
    abel
  rw [hfield, hsum] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  change E + (skewSize σ r W F).toReal + σ⁻¹ * matrixOperatorNorm H ≤ _
  linarith only [hDr, hM', hp]

/-- The two bounds of (e.sep.Ej), with both decay constants chosen before the
shell spacing. The spacing condition expresses the absorption in Step 1(ii). -/
theorem qigrowA_prefix_bounds (hd : 2 ≤ d) {cstar C_f : ℝ} (hcstar : 0 < cstar)
    (hCf : 0 < C_f) (T : ℝ) (hT : 1 ≤ T) (A : ℕ) :
    ∃ Cabs C₀ C₁ : ℝ, 0 < Cabs ∧ 0 < C₀ ∧ 0 < C₁ ∧
      ∀ Ds : ℤ, 0 < Ds → Cabs * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 / 4 →
      ∃ C_D Kmin γ₀ δ : ℝ, 0 < C_D ∧ 0 < Kmin ∧ 0 < γ₀ ∧ 0 < δ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ K ≥ Kmin, K * Real.sqrt γ ≤ δ →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (n m Ls r₀ : ℤ), (A : ℤ) ≤ Ls → r₀ + 2 ≤ A → Ls + 2 + Ds ≤ m - n →
      (∀ i ≤ m + qibDs d, QibYBound M ω T n i) →
      ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
      let X := K * Real.sqrt γ
      let S := qigrowA_count n m Ls Ds
      let k := qigrowA_index n m Ls Ds
      let i (j : ℤ) := k j + A
      let E (j r : ℤ) := qigrowA_prefixError M ω m r γ f K (qigrowA_prefix n m Ls Ds j)
      (∀ j, 1 ≤ j → j ≤ S → E j (i j) ≤ C₀ * X ∧
        ∀ r, i j ≤ r → r ≤ m → r ≤ i j + 2 * Ds →
          E j r ≤ C_D * Real.sqrt γ + C₁ * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i j)) * X) ∧
      (Ls + 2 - (A : ℤ) ≤ 2 * Ds →
        qigrowA_error M ω m m γ f K (qigrowA_prefix n m Ls Ds S) ≤
          C_D * Real.sqrt γ + C₁ * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((Ls : ℝ) - A)) * X) := by
  obtain ⟨Cm, hCm, hMid⟩ := qigrowA_intermediate hd hcstar T hT
  obtain ⟨Ci, P, γi, hCi, hP, hγi, hAdd⟩ := qigrowA_insert_bound (d := d) hd hcstar hCf A
  obtain ⟨B, γb, hB, hγb, hBack⟩ := qibackA_event d hd cstar hcstar T hT
  let L := 2 * (Ci * (1 + P))
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨Ci * Cm, L, Cm * L, mul_pos hCi hCm, hL, mul_pos hCm hL, ?_⟩
  intro Ds hDs hDsSmall
  obtain ⟨CD, γd, hCD, hγd, hD⟩ := hMid (2 * Ds).toNat
  let Q := 1 + P + Cm * L
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨CD, max CD B, min γb (min γi γd), Q⁻¹, hCD,
    hCD.trans_le (le_max_left _ _), lt_min hγb (lt_min hγi hγd), inv_pos.mpr hQ, ?_⟩
  intro γ M hM hγ K hK hXsmall ω hω n m Ls r₀ hA hsupport hdepth hY f hf hsupp X S k i E
  have hK0 : 0 ≤ K := hCD.le.trans ((le_max_left _ _).trans hK)
  have hX : 0 ≤ X := mul_nonneg hK0 (Real.sqrt_nonneg _)
  have hsmall : Q * X ≤ 1 := (mul_le_mul_of_nonneg_left hXsmall hQ.le).trans_eq
    (mul_inv_cancel₀ hQ.ne')
  have hγ' := le_min_iff.mp hγ
  have hγ'' := le_min_iff.mp hγ'.2
  obtain ⟨hS, hn, _, hm⟩ := qigrowA_endpoints hDs hdepth
  change n ≤ k 0 at hn
  change k S + Ls + 2 = m at hm
  have hmono : StrictMono k := qigrowA_index_strictMono n m Ls hDs
  have hin (j : ℤ) (hj : 0 ≤ j) : n ≤ i j := by
    have := hmono.monotone hj
    dsimp only [i]
    have : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg A
    omega
  have him (j : ℤ) (hj : j ≤ S) : i j ≤ m := by
    have := hmono.monotone hj
    dsimp only [i]
    omega
  have his (j : ℤ) : i (j + 1) = i j + Ds := by
    dsimp only [i, k]
    rw [qigrowA_index_succ]
    omega
  have hbg := (hBack γ M hM hγ'.1 ω hω n m (by have := hin 0 le_rfl; have := him 0 (by omega); omega) hY).1
  have hBD : B * Real.sqrt γ ≤ X :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK) (Real.sqrt_nonneg _)
  have hDD : CD * Real.sqrt γ ≤ X :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK) (Real.sqrt_nonneg _)
  have hmid (j : ℤ) (hj : 0 ≤ j) {r : ℤ} (hlo : i j ≤ r) (hhi : r ≤ m)
      (hgap : r ≤ i j + 2 * Ds) :
      E j r ≤ CD * Real.sqrt γ + Cm * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i j)) * E j (i j) := by
    refine hD γ M hM hγ''.2 ω hω (hin j hj) hlo hhi (by omega) hY f K _ r₀ hsupp ?_
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hqj : k q ≤ k j := hmono.monotone (Finset.mem_Icc.mp hq).2
    change k q + r₀ + 2 ≤ k j + A
    omega
  let w := (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg three_pos.le _
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ((show (0 : ℝ) ≤ (Ds : ℝ) by exact_mod_cast hDs.le)))
  have step (j : ℤ) (hj : 0 ≤ j)
      (hE : E j (i (j + 1)) ≤ X + Cm * w * (L * X)) :
      E (j + 1) (i (j + 1)) ≤ L * X := by
    have hnot : k (j + 1) ∉ qigrowA_prefix n m Ls Ds j := by
      intro hk
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hk
      have h := hmono (show q < j + 1 by have := (Finset.mem_Icc.mp hq).2; omega)
      exact h.ne heq
    have hbudget : E j (i (j + 1)) + P * X ≤ 1 := by
      refine le_trans ?_ hsmall
      dsimp only [Q]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hCm.le hw₁) (mul_nonneg hL.le hX)
      linarith only [hE, h, show (1 + P + Cm * L) * X = X + P * X + Cm * (L * X) by ring]
    have h := hAdd γ M hM hγ''.1 K hK0 f hf ω m (i (j + 1)) (k (j + 1))
      (qigrowA_prefix n m Ls Ds j) hnot (by dsimp only [i]; omega)
      (by dsimp only [i]; omega) hbudget
    rw [← qigrowA_prefix_succ n m Ls Ds hj] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hE (le_refl (P * X))) hCi.le).trans ?_)
    have habs := mul_le_mul_of_nonneg_right hDsSmall (mul_nonneg hL.le hX)
    change Ci * Cm * w * (L * X) ≤ _ at habs
    have hLX := mul_nonneg hL.le hX
    have hr : Ci * (X + Cm * w * (L * X) + P * X) =
        L * X / 2 + Ci * Cm * w * (L * X) := by dsimp only [L]; ring
    rw [hr]
    linarith only [habs, hLX]
  have hall (j : ℕ) (hj : (j : ℤ) + 1 ≤ S) : E ((j : ℤ) + 1) (i ((j : ℤ) + 1)) ≤ L * X := by
    induction j with
    | zero =>
      have h0 : qigrowA_prefix n m Ls Ds 0 = ∅ := by simp [qigrowA_prefix]
      apply step 0 le_rfl
      have hh := hbg (i 1) (hin 1 (by omega)) (him 1 (by omega))
      change qigrowA_prefixError M ω m (i 1) γ f K (qigrowA_prefix n m Ls Ds 0) ≤ _
      rw [h0, qigrowA_prefixError_empty]
      exact (hh.trans hBD).trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      rw [Int.natCast_succ]
      have hp := ih (by omega)
      apply step ((j : ℤ) + 1) (by omega)
      have hi := his ((j : ℤ) + 1)
      have hm' := hmid ((j : ℤ) + 1) (by omega)
        (r := i ((j : ℤ) + 1 + 1)) (by omega) (him _ (by omega)) (by omega)
      rw [show (i ((j : ℤ) + 1 + 1) : ℝ) - i ((j : ℤ) + 1) = Ds by
        rw [his]; push_cast; ring] at hm'
      exact hm'.trans (add_le_add hDD (mul_le_mul_of_nonneg_left hp (mul_nonneg hCm.le hw)))
  have hp :
      ∀ j, 1 ≤ j → j ≤ S → E j (i j) ≤ L * X ∧
        ∀ r, i j ≤ r → r ≤ m → r ≤ i j + 2 * Ds →
          E j r ≤ CD * Real.sqrt γ + Cm * L * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i j)) * X := by
    intro j hj hjS
    have hj' : ((j - 1).toNat : ℤ) + 1 = j := by omega
    have hjb : E j (i j) ≤ L * X := by
      rw [← hj']
      exact hall (j - 1).toNat (by omega)
    refine ⟨hjb, fun r hri hrm hgap ↦ (hmid j (by omega) hri hrm hgap).trans ?_⟩
    have hw' : 0 ≤ (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i j)) := Real.rpow_nonneg three_pos.le _
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hjb (mul_nonneg hCm.le hw')) _).trans_eq (by ring)
  refine ⟨hp, fun htop ↦ ?_⟩
  rw [qigrowA_error_eq_prefix (hI := ?_)]
  · have hh := (hp S hS le_rfl).2 m (him S le_rfl) le_rfl (by dsimp only [i]; omega)
    have hgap : (m : ℝ) - i S = (Ls : ℝ) + 2 - A := by
      exact_mod_cast (show m - i S = Ls + 2 - (A : ℤ) by dsimp only [i]; omega)
    refine hh.trans (add_le_add (le_refl (CD * Real.sqrt γ)) ?_)
    rw [hgap]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (mul_nonneg hCm.le hL.le)) hX
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hjS : k j ≤ k S := hmono.monotone (Finset.mem_Icc.mp hj).2
    change k j ≤ m
    omega

/-- The gap estimate in Step 1(iii), in terms of the prefix error below the
observation scale. There is no restored mean in this gap. -/
theorem qigrowA_gap_error (hd : 2 ≤ d) {cstar C_f : ℝ} (hcstar : 0 < cstar) (hCf : 0 < C_f) :
    ∃ C P γ₀ : ℝ, 0 < C ∧ 0 < P ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ K ≥ 0, ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      ∀ (ω : ℤ → ShellField d) (m r : ℤ) (I J : Finset ℤ),
      (∀ k ∈ I, k ≤ r) → ∀ k₀ > r, (∀ k ∈ J, k₀ ≤ k) →
      let E := qigrowA_prefixError M ω m r γ f K I
      let B := P * (K * Real.sqrt γ) * (3 : ℝ) ^ (-((k₀ : ℝ) - r) / 2)
      E + B ≤ 1 → qigrowA_error M ω m r γ f K (I ∪ J) ≤ C * (E + B) := by
  obtain ⟨C, hC, hAdd⟩ := qigrowA_perturbation d hd
  obtain ⟨P, γ₀, hP, hγ₀, hBudget⟩ := qigrowA_tail_budget d hcstar hCf
  refine ⟨C, P, γ₀, hC, hP, hγ₀, ?_⟩
  intro γ M hM hγ K hK f hf ω m r I J hI k₀ hk₀ hJ E B hsmall
  have hdj : Disjoint I J := Finset.disjoint_left.mpr fun k hi hj ↦
    (not_lt_of_ge (hI k hi)) (hk₀.trans_le (hJ k hj))
  obtain ⟨ha, hb, hF, _⟩ := qigrowA_partition_fields M ω m r γ f K hdj
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hbudget := (hBudget γ M hM hγ K hK f hf J r).1 k₀ 0 (by omega) hJ
  have hDer : (skewSize (sigmaBar M r) r (cube 0 r) (qigrowA_shiftSum γ f K J)).toReal ≤ B := by
    apply ENNReal.toReal_le_of_le_ofReal hB
    simpa only [Nat.cast_zero, mul_zero, zero_sub, neg_div, B,
      max_eq_left (sub_nonneg.mpr (Int.cast_le.mpr hk₀.le))] using hbudget
  have htail : (I ∪ J).filter (r < ·) = J := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hh, ht⟩ ↦ hh.resolve_left fun hi ↦ (not_lt_of_ge (hI k hi)) ht,
      fun hj ↦ ⟨Or.inr hj, hk₀.trans_le (hJ k hj)⟩⟩
  have h := hAdd 0 r (sigmaBar M r) hσ _ _ 0 ha hb hF (by simp [matTranspose])
    (le_trans (add_le_add (le_refl E) hDer) hsmall) (by simp [matrixOperatorNorm])
  simp only [add_zero, matrixOperatorNorm_zero, mul_zero] at h
  unfold qigrowA_error
  rw [htail, qigrowA_union_shift hdj]
  have hfield : (fun x ↦ qibTilde M.nu ω m r x +
      (qigrowA_shiftSum γ f K I x + qigrowA_shiftSum γ f K J x) -
        volumeAverageMat (cube 0 r) (qigrowA_shiftSum γ f K J)) =
      fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K I x +
        (qigrowA_shiftSum γ f K J x - volumeAverageMat (cube 0 r) (qigrowA_shiftSum γ f K J)) := by
    funext x
    abel
  rw [hfield]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl E) hDer) hC.le)

end QuenchedIntermittency.Separation
