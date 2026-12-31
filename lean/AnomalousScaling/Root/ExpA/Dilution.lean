module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Prelim.Defs.Subdivision
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # Dilution of a homogenization error around a root window -/

public section

open Homogenization
open scoped ENNReal NNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- The far term in (e.root.dilution), keeping subcubes disjoint from the window neighbourhood. -/
@[expose] noncomputable def farError (V : Window d) (x : Vec d) (i : ℤ)
    (s : ℝ) (a : CoeffField d) (σ : ℝ) : ℝ≥0∞ :=
  (∑' n : ℕ, ENNReal.ofReal ((1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * n)) *
    ⨆ Q ∈ triadicSubcubes (V.rot : Mat d) x i (i - n),
      ⨆ _ : ¬ V.IsNear Q, ENNReal.ofReal (coarseJ Q a σ)) ^ (1 / 2 : ℝ)

/-- The near term in (e.root.dilution), starting at scale c − 2 and weighted from c. -/
@[expose] noncomputable def nearError (V : Window d) (x : Vec d) (i : ℤ)
    (s : ℝ) (a : CoeffField d) (σ : ℝ) : ℝ≥0∞ :=
  (∑' n : ℕ, ENNReal.ofReal ((1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * (n + 2))) *
    ⨆ Q ∈ triadicSubcubes (V.rot : Mat d) x i (V.scale - 2 - n),
      ⨆ _ : V.IsNear Q, ENNReal.ofReal (coarseJ Q a σ)) ^ (1 / 2 : ℝ)

private theorem expA_finite_subcubes (R : Mat d) (x : Vec d) (i k : ℤ) :
    (triadicSubcubes R x i k).Finite := by
  convert (finite_cellIndex d k i).image
    (fun z : Fin d → ℤ ↦ rotCube R (x + (3 : ℝ) ^ k • fun a ↦ (z a : ℝ)) k) using 1
  ext Q
  simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, eq_comm]

theorem expA_weight_nonneg {s : ℝ} (hs : 0 < s) (n : ℝ) :
    0 ≤ (1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * n) :=
  mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith only [hs]))) (Real.rpow_nonneg zero_le_three _)

theorem expA_coe_weight {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * n)) := by
  have hr : (3 : ℝ≥0) ^ (-2 * s) ≤ 1 :=
    NNReal.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hs])
  rw [ENNReal.ofReal]
  congr 1
  refine NNReal.eq ?_
  rw [NNReal.coe_mul, NNReal.coe_sub hr, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_rpow,
    NNReal.coe_ofNat, ← Real.rpow_mul_natCast zero_le_three,
    Real.coe_toNNReal _ (expA_weight_nonneg hs n)]

theorem expA_dilution_subadd [NeZero d] {a : CoeffField d}
    (ha : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ x k, IsUniformlyElliptic (rotCube R x k) a)
    {σ : ℝ} (hσ : 0 < σ) (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (k : ℤ) :
    (coarseJ (rotCube R x k) a σ).toNNReal ≤
      (∑ᶠ Q ∈ triadicSubcubes R x k (k - 1), (coarseJ Q a σ).toNNReal) / 3 ^ d := by
  have h := coarseJ_rotCube_le_average hR (ha R hR x k) hσ 1
  simp only [Nat.cast_one, mul_one] at h
  have hf := expA_finite_subcubes R x k (k - 1)
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h ⊢
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_sum,
    Real.coe_toNNReal _ (coarseJ_nonneg ..)]
  simpa only [Real.coe_toNNReal _ (coarseJ_nonneg ..)] using h

theorem expA_iSup_ofReal {α : Type*} {S : Set α} (hf : S.Finite) {f : α → ℝ} :
    (⨆ q ∈ S, ENNReal.ofReal (f q)) = ENNReal.ofReal (sSup (f '' S)) := by
  by_cases he : S.Nonempty
  · have hb := (hf.image f).bddAbove
    refine le_antisymm (iSup₂_le fun q hq ↦ ENNReal.ofReal_le_ofReal (le_csSup hb ⟨q, hq, rfl⟩)) ?_
    obtain ⟨q, hq, hmax⟩ := (he.image f).csSup_mem (hf.image f)
    rw [← hmax]
    exact le_iSup₂ (f := fun q (_ : q ∈ S) ↦ ENNReal.ofReal (f q)) q hq
  · simp [Set.not_nonempty_iff_eq_empty.1 he]

/-- **(e.root.dilution)** (07:281–285), with the upper bound on the far term used at 07:289.
Uniform ellipticity on rotated cubes supplies the subadditivity of the coarse response. -/
theorem root_error_dilution (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (V : Window d) (x : Vec d) (i : ℤ), V.scale ≤ i →
      ∀ (s : ℝ), 0 < s → s ≤ 1 / 4 → ∀ (a : CoeffField d),
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ y k, IsUniformlyElliptic (rotCube R y k) a) →
      ∀ σ : ℝ, 0 < σ →
      let E := ENNReal.ofReal (homogErrorS s (V.rot : Mat d) x i a σ)
      farError V x i s a σ ≤ E ∧
        E ≤ (C : ℝ≥0∞) * (farError V x i s a σ +
          (3 : ℝ≥0∞) ^ (-s * ((i : ℝ) - V.scale)) * nearError V x i s a σ) := by
  have hρ : 1 ≤ rho2 d := by
    unfold rho2
    exact le_add_of_nonneg_of_le (pow_nonneg zero_le_three _) (by norm_num)
  obtain ⟨C, hC, hDil⟩ := rotCube_dilution d hd (rho2 d) hρ
  refine ⟨C, hC, fun V x i hci s hs hs' a ha σ hσ ↦ ?_⟩
  let R : Mat d := V.rot
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := V.rot.2
  let M := fun Q ↦ (coarseJ Q a σ).toNNReal
  let B := V.nbhd (rho2 d)
  let r := (3 : ℝ≥0) ^ (-2 * s)
  let w := fun n : ℕ ↦ (1 - r) * r ^ n
  let A := fun k : ℤ ↦ triadicSubcubes R x i k
  let level := fun (k : ℤ) (P : Set (Vec d) → Prop) ↦ sSup (M '' {Q | Q ∈ A k ∧ P Q})
  have hB (u : Vec d) (hu : u ∈ B) :
      ∃ v ∈ rotCube R V.centre V.scale,
        Homogenization.Book.Ch02.vecNorm (u - v) ≤ rho2 d * Real.sqrt d * (3 : ℝ) ^ V.scale :=
    let ⟨v, hv, huv⟩ := hu
    ⟨v, hv, huv.le⟩
  have h := hDil M (expA_dilution_subadd ha hσ) R hR x i s hs hs' V.scale hci R hR V.centre B hB
  have hlevel (k : ℤ) (P : Set (Vec d) → Prop) :
      (level k P : ℝ≥0∞) = ⨆ Q ∈ A k, ⨆ _ : P Q, ENNReal.ofReal (coarseJ Q a σ) := by
    have hf := (expA_finite_subcubes R x i k).subset (show {Q | Q ∈ A k ∧ P Q} ⊆ A k from
      fun _ hQ ↦ hQ.1)
    rw [show level k P = sSup (M '' {Q | Q ∈ A k ∧ P Q}) from rfl,
      ENNReal.coe_sSup (hf.image M).bddAbove, iSup_image]
    exact iSup_congr fun Q ↦ iSup_and
  have hall (k : ℤ) :
      ((max (level k V.IsNear) (level k (fun Q ↦ ¬V.IsNear Q)) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (sSup ((fun Q ↦ coarseJ Q a σ) '' A k)) := by
    rw [ENNReal.coe_max, hlevel, hlevel, ← expA_iSup_ofReal (expA_finite_subcubes R x i k)]
    change _ = ⨆ Q ∈ A k, ENNReal.ofReal (coarseJ Q a σ)
    have hle (P : Set (Vec d) → Prop) :
        (⨆ Q ∈ A k, ⨆ _ : P Q, ENNReal.ofReal (coarseJ Q a σ)) ≤
          ⨆ Q ∈ A k, ENNReal.ofReal (coarseJ Q a σ) :=
      iSup₂_le fun Q hQ ↦ iSup_le fun _ ↦
        le_iSup₂ (f := fun Q (_ : Q ∈ A k) ↦ ENNReal.ofReal (coarseJ Q a σ)) Q hQ
    refine le_antisymm (max_le (hle _) (hle _)) (iSup₂_le fun Q hQ ↦ ?_)
    by_cases hn : V.IsNear Q
    · exact le_max_of_le_left (le_iSup₂_of_le Q hQ (le_iSup_of_le hn le_rfl))
    · exact le_max_of_le_right (le_iSup₂_of_le Q hQ (le_iSup_of_le hn le_rfl))
  have hterm (n : ℕ) :
      (↑(w n * max (level (i - n) V.IsNear) (level (i - n) (fun Q ↦ ¬V.IsNear Q))) : ℝ≥0∞) =
        ENNReal.ofReal ((1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
          sSup ((fun Q ↦ coarseJ Q a σ) '' A (i - n))) := by
    rw [ENNReal.coe_mul, hall, show (w n : ℝ≥0∞) = _ from expA_coe_weight hs n,
      ← ENNReal.ofReal_mul (expA_weight_nonneg hs n)]
    simp only [← neg_mul]
  have hsum := hasSum_homogErrorS_sq hR (ha R hR x i) hs hσ
  have hE : (∑' n : ℕ, (↑(w n * max (level (i - n) V.IsNear)
        (level (i - n) (fun Q ↦ ¬V.IsNear Q))) : ℝ≥0∞)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (homogErrorS s R x i a σ) := by
    have hpos (n : ℕ) :
        0 ≤ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
          sSup ((fun Q ↦ coarseJ Q a σ) '' A (i - n)) :=
      mul_nonneg (by simpa only [neg_mul] using expA_weight_nonneg hs n)
        (Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..))
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (homogErrorS_nonneg hs R x i a σ)]
  have hf : (∑' n : ℕ, (↑(w n * level (i - n) (fun Q ↦ ¬V.IsNear Q)) : ℝ≥0∞)) ^
      (1 / 2 : ℝ) = farError V x i s a σ := by
    unfold farError
    congr 1
    exact tsum_congr fun n ↦ by
      rw [ENNReal.coe_mul, hlevel, show (w n : ℝ≥0∞) = _ from expA_coe_weight hs n]
  have hn : (∑' n : ℕ, (↑(w (n + 2) * level (i - ((n + ((i - V.scale).toNat + 2) : ℕ) : ℤ))
        V.IsNear) : ℝ≥0∞)) ^ (1 / 2 : ℝ) = nearError V x i s a σ := by
    unfold nearError
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hk : i - ((n + ((i - V.scale).toNat + 2) : ℕ) : ℤ) = V.scale - 2 - n := by omega
    rw [hk, ENNReal.coe_mul, hlevel, show (w (n + 2) : ℝ≥0∞) = _ from expA_coe_weight hs (n + 2),
      Nat.cast_add, Nat.cast_ofNat]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← hf, ← hE]
    exact h.1
  · rw [← hE, ← hf, ← hn]
    exact h.2

end AnomalousScaling.Root
