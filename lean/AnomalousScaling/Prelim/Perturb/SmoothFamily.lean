module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Prelim.Perturb.Discounts
import AnomalousScaling.Prelim.Perturb.FamilyPointwise
import AnomalousScaling.Prelim.Perturb.FamilyScales
import AnomalousScaling.Prelim.Perturb.FamilySummable
import AnomalousScaling.Prelim.Perturb.ScaleComparison
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.SizeBounds

/-!
# Smooth perturbations of weighted families

AZ §5.4, Lemma `l.pre.perturb` (b.1), source lines 147–153 and 183–192.
The supremum is taken before the maximum on each scale.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_family_discount_ratio {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32) :
    (1 - (3 : ℝ) ^ (-(2 * (1 / 8 : ℝ)))) /
      (1 - (3 : ℝ) ^ (-(2 * (1 / 8 - s)))) ≤ 8 := by
  have h := perturb_discount_ge (s := 1 / 8 - s) (by linarith) (by linarith)
  have hc : 0 < 1 - (3 : ℝ) ^ (-(2 * (1 / 8 - s))) := by linarith
  rw [div_le_iff₀ hc]
  have h3 := Real.rpow_nonneg three_pos.le (-(2 * (1 / 8 : ℝ)))
  linarith

/-- AZ Lemma 5.4(b.1), with the supremum taken over all smooth skew fields of
size at most `B` separately on each cube. Every such supremum is finite.
The same constant bounds each individual perturbation. -/
theorem familyError_add_smooth_skew_sup_le [NeZero d] (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℤ} {s σ : ℝ}, 0 < s → s ≤ 1 / 32 → 0 < σ →
      ∀ {U : Set (Vec d)}, IsOpen U → Bornology.IsBounded U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ l) →
      ∀ {G : Set (Vec d)}, MeasurableSet G → 0 < (volume G).toReal → G ⊆ U →
      ∀ {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ}, IsWeightedFamily A w → IsSubdivisionClosed A →
      (∀ k > l + 2, A k = ∅) →
      (∀ k, (A k).Nonempty → w k =
        (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ))) →
      (∀ k, ∀ Q ∈ A k, Q ⊆ U) →
      ∀ {a : CoeffField d}, IsUniformlyElliptic U a →
      ∀ {B : ℝ}, 0 ≤ B →
      let S (Q : Set (Vec d)) :=
        ⨆ K : {K : Vec d → Mat d // IsSkewW2Infty U K ∧ skewSize σ l U K ≤ ENNReal.ofReal B},
          ENNReal.ofReal (coarseJ Q (fun y ↦ a y + (K.1 y - volumeAverageMat G K.1)) σ)
      let E := familyError A w a σ
      let F (k : ℤ) := w k * sSup ((fun Q ↦ (S Q).toReal) '' A k)
      let R := C * s⁻¹ * (1 + E + B) ^ 2 * (E + B)
      (∀ k, ∀ Q ∈ A k, S Q ≠ ∞) ∧ Summable F ∧ Real.sqrt (∑' k, F k) ≤ R ∧
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty U K → skewSize σ l U K ≤ ENNReal.ofReal B →
        Summable (fun k ↦ w k * sSup ((fun Q ↦
          coarseJ Q (fun y ↦ a y + (K y - volumeAverageMat G K)) σ) '' A k)) ∧
        familyError A w (fun y ↦ a y + (K y - volumeAverageMat G K)) σ ≤ R := by
  obtain ⟨C, hC, hpoint⟩ := perturb_family_cube_le hd C₀
  refine ⟨Real.sqrt (8 * C), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro l s σ hs hs' hσ U hU hUb hconv hdiam G hG hGvol hGU A w₀ hA₀ hclosed htop hw₀ hsub
    a ha B hB S E₀ F₀ R₀
  let w (k : ℤ) := if k ≤ l + 2 then
    (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ)) else 0
  have hw (k : ℤ) (hk : k ≤ l + 2) : w k =
      (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ)) := ite_eq_left hk
  have hwzero (k : ℤ) (hk : ¬ k ≤ l + 2) : w k = 0 := ite_eq_right hk
  have hww (f : Set (Vec d) → ℝ) (k : ℤ) :
      w₀ k * sSup (f '' A k) = w k * sSup (f '' A k) := by
    rcases (A k).eq_empty_or_nonempty with h | h
    · simp [h]
    · have hk : k ≤ l + 2 := by
        by_contra hn
        rw [htop k (lt_of_not_ge hn)] at h
        exact Set.not_nonempty_empty h
      rw [hw₀ k h, hw k hk]
  have hfamily (b : CoeffField d) : familyError A w₀ b σ = familyError A w b σ :=
    congrArg Real.sqrt (tsum_congr (hww (fun Q ↦ coarseJ Q b σ)))
  have hEeq : E₀ = familyError A w a σ := hfamily a
  have hFeq : F₀ = fun k ↦ w k * sSup ((fun Q ↦ (S Q).toReal) '' A k) :=
    funext (hww (fun Q ↦ (S Q).toReal))
  dsimp only [R₀]
  rw [hEeq, hFeq]
  simp only [hww, hfamily]
  let E := familyError A w a σ
  let F (k : ℤ) := w k * sSup ((fun Q ↦ (S Q).toReal) '' A k)
  let R := Real.sqrt (8 * C) * s⁻¹ * (1 + E + B) ^ 2 * (E + B)
  obtain ⟨hwsum, hwtsum⟩ := perturb_discount_mass hs hs' l w hw
  have hwid (k : ℤ) : (if k ≤ l + 2 then w k else 0) = w k := by
    by_cases hk : k ≤ l + 2
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, hwzero k hk]
  simp only [hwid] at hwsum hwtsum
  have hA : IsWeightedFamily A w := by
    refine ⟨⟨l + 2, fun k hk ↦ ⟨htop k hk, hwzero k (not_le_of_gt hk)⟩⟩, hA₀.2.1, hA₀.2.2.1, ?_, hwsum⟩
    intro k
    by_cases hk : k ≤ l + 2
    · rw [hw k hk]
      exact mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
        (Real.rpow_nonneg three_pos.le _)
    · rw [hwzero k hk]
  have hSum := perturb_familyError_summable ha hA hsub hσ
  let M (k : ℤ) := sSup {z : ℝ |
    ∃ T ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ x : Vec d,
      rotCube T x k ∈ A k ∧ z = homogErrorS (1 / 8) T x k a σ ^ 2}
  let T := C * (s⁻¹ ^ 2 * (1 + E + B) ^ 4)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hM₀ (k : ℤ) : 0 ≤ M k :=
    Real.sSup_nonneg fun _ ⟨_, _, _, _, he⟩ ↦ he ▸ sq_nonneg _
  obtain ⟨hMsum, hMtsum⟩ := tsum_family_homogErrorS_sq_le hA hclosed htop ha hsub hσ hs
    (by linarith : s < 1 / 8) hw hSum
  change Summable (fun k ↦ w k * M k) at hMsum
  change ∑' k, w k * M k ≤ _ at hMtsum
  have hMtsum' : ∑' k, w k * M k ≤ 8 * E ^ 2 := hMtsum.trans
    (mul_le_mul_of_nonneg_right (perturb_family_discount_ratio hs hs') (sq_nonneg _))
  have hdom (k : ℤ) (hk : k ≤ l + 2) (Q : Set (Vec d)) (hQ : Q ∈ A k) :
      S Q ≤ ENNReal.ofReal (T * (M k + B ^ 2)) := by
    obtain ⟨R₀, hR₀, x, rfl⟩ := hA.2.2.1 k Q hQ
    have hMbd : BddAbove {z : ℝ |
        ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ x : Vec d,
          rotCube R x k ∈ A k ∧ z = homogErrorS (1 / 8) R x k a σ ^ 2} := by
      refine ⟨((1 - (3 : ℝ) ^ (-(2 * (1 / 8 : ℝ)))) /
        (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ))) * E ^ 2, ?_⟩
      rintro _ ⟨R₁, hR₁, x₁, hQ₁, rfl⟩
      exact homogErrorS_sq_le_familyError_sq hA hclosed hk hR₁ hQ₁
        (perturb_elliptic_restrict ha (hsub k _ hQ₁)) hσ hs (by linarith : s ≤ 1 / 8) hw hSum
    have hm : homogErrorS (1 / 8) R₀ x k a σ ^ 2 ≤ M k :=
      le_csSup hMbd ⟨R₀, hR₀, x, hQ, rfl⟩
    refine iSup_le fun K ↦ ENNReal.ofReal_le_ofReal ?_
    exact (hpoint hs hs' hσ hU hUb hconv hdiam hG hGvol hGU hA hclosed hw ha hSum hk
      hR₀ hQ (hsub k _ hQ) hB K.2.1 K.2.2).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hm _) hT)
  have hfin (k : ℤ) (Q : Set (Vec d)) (hQ : Q ∈ A k) : S Q ≠ ∞ := by
    have hk : k ≤ l + 2 := by
      by_contra hn
      rw [htop k (lt_of_not_ge hn)] at hQ
      exact hQ
    exact ((hdom k hk Q hQ).trans_lt ENNReal.ofReal_lt_top).ne
  let J (k : ℤ) := T * (w k * M k + B ^ 2 * w k)
  have hJsum : Summable J := (hMsum.add (hwsum.mul_left (B ^ 2))).mul_left T
  have hF₀ (k : ℤ) : 0 ≤ F k :=
    mul_nonneg (hA.2.2.2.1 k) (Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ ENNReal.toReal_nonneg)
  have hFJ (k : ℤ) : F k ≤ J k := by
    by_cases hk : k ≤ l + 2
    · have hnon := mul_nonneg hT (add_nonneg (hM₀ k) (sq_nonneg B))
      have hsup : sSup ((fun Q ↦ (S Q).toReal) '' A k) ≤ T * (M k + B ^ 2) := by
        apply Real.sSup_le
        · rintro _ ⟨Q, hQ, rfl⟩
          exact ENNReal.toReal_le_of_le_ofReal hnon (hdom k hk Q hQ)
        · exact hnon
      refine (mul_le_mul_of_nonneg_left hsup (hA.2.2.2.1 k)).trans_eq ?_
      dsimp only [J]
      ring
    · simp [F, J, hwzero k hk]
  have hfs := Summable.of_nonneg_of_le hF₀ hFJ hJsum
  have hJR : ∑' k, J k ≤ R ^ 2 := by
    simp only [J, tsum_mul_left]
    rw [hMsum.tsum_add (hwsum.mul_left (B ^ 2)), tsum_mul_left]
    have hh := add_le_add hMtsum' (mul_le_mul_of_nonneg_left hwtsum (sq_nonneg B))
    refine (mul_le_mul_of_nonneg_left hh hT).trans ?_
    dsimp only [R, T]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * C)]
    have hh' : 8 * E ^ 2 + B ^ 2 * 2 ≤ 8 * (E + B) ^ 2 := by
      nlinarith only [mul_nonneg hE hB, sq_nonneg B]
    have hhh := mul_le_mul_of_nonneg_left hh'
      (show 0 ≤ C * (s⁻¹ ^ 2 * (1 + E + B) ^ 4) by positivity)
    nlinarith only [hhh]
  have hR' : Real.sqrt (∑' k, F k) ≤ R :=
    (Real.sqrt_le_sqrt ((hfs.tsum_le_tsum hFJ hJsum).trans hJR)).trans_eq (Real.sqrt_sq hR)
  refine ⟨hfin, hfs, hR', ?_⟩
  intro K hK hKS
  let b : CoeffField d := fun y ↦ a y + (K y - volumeAverageMat G K)
  let f (k : ℤ) := w k * sSup ((fun Q ↦ coarseJ Q b σ) '' A k)
  have hf₀ (k : ℤ) : 0 ≤ f k :=
    mul_nonneg (hA.2.2.2.1 k) (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q b σ)
  have hfF (k : ℤ) : f k ≤ F k := by
    refine mul_le_mul_of_nonneg_left ?_ (hA.2.2.2.1 k)
    apply Real.sSup_le
    · rintro _ ⟨Q, hQ, rfl⟩
      have hh : ENNReal.ofReal (coarseJ Q b σ) ≤ S Q :=
        le_iSup_of_le ⟨K, hK, hKS⟩ le_rfl
      have hj := ENNReal.toReal_mono (hfin k Q hQ) hh
      rw [ENNReal.toReal_ofReal (coarseJ_nonneg Q b σ)] at hj
      exact hj.trans (le_csSup ((hA.2.1 k).image _).bddAbove ⟨Q, hQ, rfl⟩)
    · exact Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ ENNReal.toReal_nonneg
  have hf := Summable.of_nonneg_of_le hf₀ hfF hfs
  exact ⟨hf, (Real.sqrt_le_sqrt (hf.tsum_le_tsum hfF hfs)).trans hR'⟩

/-- AZ Lemma 5.4(b.1) with the actual skew size of the chosen field. -/
theorem familyError_add_smooth_skew_le [NeZero d] (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℤ} {s σ : ℝ}, 0 < s → s ≤ 1 / 32 → 0 < σ →
      ∀ {U : Set (Vec d)}, IsOpen U → Bornology.IsBounded U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ l) →
      ∀ {G : Set (Vec d)}, MeasurableSet G → 0 < (volume G).toReal → G ⊆ U →
      ∀ {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ}, IsWeightedFamily A w → IsSubdivisionClosed A →
      (∀ k > l + 2, A k = ∅) →
      (∀ k, (A k).Nonempty → w k =
        (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ))) →
      (∀ k, ∀ Q ∈ A k, Q ⊆ U) →
      ∀ {a : CoeffField d}, IsUniformlyElliptic U a →
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty U K →
      let E := familyError A w a σ
      let B := (skewSize σ l U K).toReal
      Summable (fun k ↦ w k * sSup ((fun Q ↦
        coarseJ Q (fun y ↦ a y + (K y - volumeAverageMat G K)) σ) '' A k)) ∧
      familyError A w (fun y ↦ a y + (K y - volumeAverageMat G K)) σ ≤
        C * s⁻¹ * (1 + E + B) ^ 2 * (E + B) := by
  obtain ⟨C, hC, hmain⟩ := familyError_add_smooth_skew_sup_le hd C₀
  refine ⟨C, hC, ?_⟩
  intro l s σ hs hs' hσ U hU hUb hconv hdiam G hG hGvol hGU A w hA hclosed htop hw hsub
    a ha K hK E B
  have hfin := (perturb_skewSize_bounds hU hUb hK hσ l).1
  have hsize : skewSize σ l U K ≤ ENNReal.ofReal B := (ENNReal.ofReal_toReal hfin).ge
  exact (hmain hs hs' hσ hU hUb hconv hdiam hG hGvol hGU hA hclosed htop hw hsub ha
    ENNReal.toReal_nonneg).2.2.2 hK hsize

end AnomalousScaling
