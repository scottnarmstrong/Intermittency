module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Defs.Subdivision
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Defs.Response
import AnomalousScaling.Root.ExpA.Dilution
import AnomalousScaling.Weighted.TransferB.BadPrelim

/-! # Dilution around a concentric subcube in Proposition 10.3, Step 1(i) -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

private theorem qigrowA_near_subcube {k i r : ℤ} (hki : k ≤ i)
    {Q : Set (Vec d)} (hQ : Q ∈ triadicSubcubes 1 0 r k)
    (hnear : (Q ∩ cube 0 i).Nonempty) : Q ∈ triadicSubcubes 1 0 i k := by
  obtain ⟨z, _, rfl⟩ := hQ
  rw [compare_rotCube_one] at hnear
  obtain ⟨p, hp, hi⟩ := hnear
  refine ⟨z, ?_, rfl⟩
  change ((3 : ℝ) ^ k • fun a ↦ (z a : ℝ)) ∈ openCubeSet (originCube d i)
  rw [compare_mem_originCube]
  simp only [zero_add, compare_mem_cube, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul] at hp hi
  intro a
  change |(3 : ℝ) ^ k * (z a : ℝ)| < (3 : ℝ) ^ i / 2
  have hpos : 0 < (3 : ℝ) ^ k := zpow_pos three_pos _
  let N := (i - k).toNat
  have hN : (N : ℤ) = i - k := Int.toNat_of_nonneg (sub_nonneg.mpr hki)
  have he : (3 : ℝ) ^ i = (3 : ℝ) ^ k * (3 : ℤ) ^ N := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ three_ne_zero, hN, add_sub_cancel]
  have htri := abs_add_le (p a) (-(p a - (3 : ℝ) ^ k * (z a : ℝ)))
  rw [abs_neg, show p a + -(p a - (3 : ℝ) ^ k * (z a : ℝ)) =
    (3 : ℝ) ^ k * (z a : ℝ) by ring] at htri
  have hlt : |(3 : ℝ) ^ k * (z a : ℝ)| < (3 : ℝ) ^ i / 2 + (3 : ℝ) ^ k / 2 :=
    htri.trans_lt (add_lt_add (hi a) (hp a))
  rw [he, abs_mul, abs_of_pos hpos] at hlt ⊢
  have hb : (2 * |z a| : ℤ) < (3 : ℤ) ^ N + 1 := by
    have hm : |(z a : ℝ)| < (((3 : ℤ) ^ N : ℝ) + 1) / 2 := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      linarith only [hlt, show (3 : ℝ) ^ k * (((3 : ℤ) ^ N : ℝ) + 1) / 2 =
        (3 : ℝ) ^ k * ((3 : ℤ) ^ N : ℝ) / 2 + (3 : ℝ) ^ k / 2 by ring]
    exact_mod_cast (show 2 * |(z a : ℝ)| < ((3 : ℤ) ^ N : ℝ) + 1 by simpa only [mul_comm] using (lt_div_iff₀ two_pos).mp hm)
  have hodd : Odd ((3 : ℤ) ^ N) := (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow
  obtain ⟨b, hb'⟩ := hodd
  have hs : (2 * |z a| : ℤ) < (3 : ℤ) ^ N := by omega
  have hs' : 2 * |(z a : ℝ)| < ((3 : ℤ) ^ N : ℝ) := by exact_mod_cast hs
  rw [mul_div_assoc]
  exact mul_lt_mul_of_pos_left ((lt_div_iff₀ two_pos).2 (by simpa only [mul_comm] using hs')) hpos

variable [NeZero d]

/-- A coefficient modification supported in the intermediate cube contributes
to the outer error with weight 3^(-s*(r-i)). Both terms use the same comparator. -/
theorem qigrowA_dilution (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {i r : ℤ}, i ≤ r → ∀ {s σ : ℝ}, 0 < s → s ≤ 1 / 4 → 0 < σ →
      ∀ {a b : CoeffField d},
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ x k, IsUniformlyElliptic (rotCube R x k) a) →
      IsUniformlyElliptic (rotCube 1 0 r) b → Set.EqOn a b (cube 0 i)ᶜ →
      homogErrorS s 1 0 r a σ ≤ C * (homogErrorS s 1 0 r b σ +
        (3 : ℝ) ^ (-s * ((r : ℝ) - i)) * homogErrorS s 1 0 i a σ) := by
  obtain ⟨C, hC, hD⟩ := rotCube_dilution d hd 1 le_rfl
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  intro i r hir s σ hs hs' hσ a b ha hb heq
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  let J (Q : Set (Vec d)) := (coarseJ Q a σ).toNNReal
  let T (k : ℤ) (P : Set (Vec d) → Prop) :=
    sSup (J '' {Q | Q ∈ triadicSubcubes 1 0 r k ∧ P Q})
  let P (Q : Set (Vec d)) := (Q ∩ cube 0 i).Nonempty
  have hN (u : Vec d) (hu : u ∈ cube (0 : Vec d) i) :
      ∃ v ∈ rotCube 1 (0 : Vec d) i, vecNorm (u - v) ≤ 1 * Real.sqrt d * (3 : ℝ) ^ i := by
    rw [compare_rotCube_one]
    exact ⟨u, hu, by rw [sub_self]; simp [vecNorm]; positivity⟩
  have h := (hD J (expA_dilution_subadd ha hσ) 1 hR 0 r s hs hs' i hir 1 hR 0 (cube 0 i) hN).2
  let w := Weighted.transferWeight s
  have hlevel (k : ℤ) (hk : k ≤ r) (p : Set (Vec d) → Prop) :
      (T k p : ℝ≥0∞) = ⨆ Q ∈ triadicSubcubes 1 0 r k, ⨆ _ : p Q, ENNReal.ofReal (coarseJ Q a σ) := by
    have hf := (Weighted.finite_triadicSubcubes 1 (0 : Vec d) hk).subset
      (show {Q | Q ∈ triadicSubcubes 1 (0 : Vec d) r k ∧ p Q} ⊆ _ from fun _ hQ ↦ hQ.1)
    rw [show T k p = sSup (J '' {Q | Q ∈ triadicSubcubes 1 0 r k ∧ p Q}) from rfl,
      ENNReal.coe_sSup (hf.image J).bddAbove, iSup_image]
    exact iSup_congr fun Q ↦ iSup_and
  have hall (n : ℕ) :
      ((max (T (r - n) P) (T (r - n) (fun Q ↦ ¬ P Q)) : ℝ≥0) : ℝ≥0∞) =
        ⨆ Q ∈ triadicSubcubes 1 0 r (r - n), ENNReal.ofReal (coarseJ Q a σ) := by
    rw [ENNReal.coe_max, hlevel _ (by omega), hlevel _ (by omega)]
    refine le_antisymm (max_le (iSup₂_mono fun _ _ ↦ iSup_le fun _ ↦ le_rfl)
      (iSup₂_mono fun _ _ ↦ iSup_le fun _ ↦ le_rfl)) (iSup₂_le fun Q hQ ↦ ?_)
    by_cases hQn : P Q
    · exact le_max_of_le_left (le_iSup₂_of_le Q hQ (le_iSup_of_le hQn le_rfl))
    · exact le_max_of_le_right (le_iSup₂_of_le Q hQ (le_iSup_of_le hQn le_rfl))
  have hfar (n : ℕ) :
      (T (r - n) (fun Q ↦ ¬ P Q) : ℝ≥0∞) ≤
        ⨆ Q ∈ triadicSubcubes 1 0 r (r - n), ENNReal.ofReal (coarseJ Q b σ) := by
    rw [hlevel _ (by omega)]
    refine iSup₂_le fun Q hQ ↦ iSup_le fun hQf ↦ ?_
    have hmeas : MeasurableSet Q := by
      obtain ⟨z, _, rfl⟩ := hQ
      rw [compare_rotCube_one]
      exact (cube_isDomain _ _).1.measurableSet
    have hab : a =ᵐ[volume.restrict Q] b := (ae_restrict_mem hmeas).mono fun u hu ↦
      heq (fun hi ↦ hQf ⟨u, hu, hi⟩)
    rw [coarseJ_congr_ae hab]
    exact le_iSup₂_of_le Q hQ le_rfl
  have hnear (n : ℕ) :
      (T (r - ((n + ((r - i).toNat + 2) : ℕ) : ℤ)) P : ℝ≥0∞) ≤
        ⨆ Q ∈ triadicSubcubes 1 0 i (i - ((n + 2 : ℕ) : ℤ)), ENNReal.ofReal (coarseJ Q a σ) := by
    have he : r - ((n + ((r - i).toNat + 2) : ℕ) : ℤ) = i - ((n + 2 : ℕ) : ℤ) := by omega
    rw [he, hlevel _ (by omega)]
    exact iSup₂_le fun Q hQ ↦ iSup_le fun hn ↦
      le_iSup₂_of_le Q (qigrowA_near_subcube (by omega) hQ hn) le_rfl
  have hw (n : ℕ) (u : ℝ≥0) :
      (((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n * u : ℝ≥0) : ℝ≥0∞) =
        w n * (u : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, expA_coe_weight hs, show w n = ENNReal.ofReal ((1 - (3 : ℝ) ^ (-2 * s)) *
      (3 : ℝ) ^ (-2 * s * n)) by simp only [w, Weighted.transferWeight, neg_mul]]
  let v := fun n : ℕ ↦ (1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n
  change (∑' n : ℕ, (↑(v n * max (T (r - n) P) (T (r - n) (fun Q ↦ ¬ P Q))) : ℝ≥0∞)) ^ (1 / 2 : ℝ) ≤
    (C : ℝ≥0∞) * ((∑' n : ℕ, (↑(v n * T (r - n) (fun Q ↦ ¬ P Q)) : ℝ≥0∞)) ^ (1 / 2 : ℝ) +
    (3 : ℝ≥0∞) ^ (-s * ((r : ℝ) - i)) *
      (∑' n : ℕ, (↑(v (n + 2) * T (r - ((n + ((r - i).toNat + 2) : ℕ) : ℤ)) P) : ℝ≥0∞)) ^ (1 / 2 : ℝ)) at h
  simp only [v, hw, hall] at h
  rw [← Weighted.ofReal_homogErrorS_eq_tsum hR (ha 1 hR 0 r) hs hσ] at h
  have hf := ENNReal.rpow_le_rpow
    (ENNReal.tsum_le_tsum (fun n ↦ mul_le_mul_right (hfar n) (w n))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Weighted.ofReal_homogErrorS_eq_tsum hR hb hs hσ] at hf
  have hn := ENNReal.rpow_le_rpow
    (ENNReal.tsum_le_tsum (fun n ↦ mul_le_mul_right (hnear n) (w (n + 2)))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htail := ENNReal.rpow_le_rpow (ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun n : ℕ ↦ n + 2) from fun _ _ h' ↦ Nat.add_right_cancel h')
    (fun n ↦ w n * ⨆ Q ∈ triadicSubcubes 1 (0 : Vec d) i (i - n), ENNReal.ofReal (coarseJ Q a σ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Weighted.ofReal_homogErrorS_eq_tsum hR (ha 1 hR 0 i) hs hσ] at htail
  have hh := h.trans (mul_le_mul_right (add_le_add hf
    (mul_le_mul_right (hn.trans htail) ((3 : ℝ≥0∞) ^ (-s * ((r : ℝ) - i))))) (C : ℝ≥0∞))
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _),
    ← ENNReal.ofReal_add (homogErrorS_nonneg hs 1 0 r b σ)
      (mul_nonneg (Real.rpow_nonneg three_pos.le _) (homogErrorS_nonneg hs 1 0 i a σ)),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (add_nonneg
    (homogErrorS_nonneg hs 1 0 r b σ) (mul_nonneg (Real.rpow_nonneg three_pos.le _)
      (homogErrorS_nonneg hs 1 0 i a σ))))).mp hh

end QuenchedIntermittency.Separation
