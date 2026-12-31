module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Root.Moments.Subdivision
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Weighted.TransferB.Dilution

/-! # Comparison of the errors at two strict indices

Step D5.2 of `sections/13-bshells.tex`. If the errors `ℰ_w` of the cubes of a set `𝒯` of subcubes of
scale `l'` of a cube `U` are at most `H`, then for `v > w` the part of `ℰ_v(U)` which comes from the
cubes tiled by cubes of `𝒯` or contained in one is at most `C_{v,w} H`. -/

public section

open MeasureTheory Homogenization
open AnomalousScaling

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The subcubes of `U = R(x + □_l)` which lie in a cube of `𝒯`, a set of subcubes of scale `l'`
(for the scales `k ≤ l'`), or are tiled up to boundaries by cubes of `𝒯` (for `l' < k ≤ l`). The set
`𝒯` is given by the lattice points of its cubes. -/
@[expose] def tiledFamily (R : Mat d) (x : Vec d) (l l' : ℤ) (T : Set (Fin d → ℤ)) :
    ℤ → Set (Set (Vec d)) := fun k ↦
  {Q | (k ≤ l' ∧ ∃ t ∈ T, Q ∈ triadicSubcubes R (x + (3 : ℝ) ^ l' • fun i ↦ (t i : ℝ)) l' k) ∨
    (l' < k ∧ k ≤ l ∧ ∃ z ∈ cellIndex d k l, Q = rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k ∧
      ∀ y ∈ cellIndex d l' k, ∃ t ∈ T, x + ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) +
        ((3 : ℝ) ^ l' • fun i ↦ (y i : ℝ)) = x + (3 : ℝ) ^ l' • fun i ↦ (t i : ℝ))}

/-- The constant of the comparison of the indices `v > w`. -/
@[expose] noncomputable def strictIndexConst (v w : ℝ) : ℝ :=
  1 + (1 - (3 : ℝ) ^ (-(2 * v))) / (1 - (3 : ℝ) ^ (-(2 * (v - w))))

private theorem one_sub_pos {s : ℝ} (hs : 0 < s) : 0 < 1 - (3 : ℝ) ^ (-(2 * s)) :=
  sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem strictIndexConst_pos {v w : ℝ} (hv : 0 < v) (hvw : w < v) : 0 < strictIndexConst v w :=
  add_pos one_pos (div_pos (one_sub_pos hv) (one_sub_pos (sub_pos.2 hvw)))

variable [NeZero d]

/-- The response on a cube of the family. -/
private theorem coarseJ_le_of_mem_tiledFamily {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l l' : ℤ} (hl : l' ≤ l)
    {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) {σ w H : ℝ} (hσ : 0 < σ)
    (hw : 0 < w) {T : Set (Fin d → ℤ)} (hT : T ⊆ cellIndex d l' l)
    (hH : ∀ t ∈ T, homogErrorS w R (x + (3 : ℝ) ^ l' • fun i ↦ (t i : ℝ)) l' a σ ≤ H) {k : ℤ}
    {Q : Set (Vec d)} (hQ : Q ∈ tiledFamily R x l l' T k) :
    coarseJ Q a σ ≤ if k ≤ l' then (3 : ℝ) ^ (2 * w * ((l' - k : ℤ) : ℝ)) * H ^ 2 else H ^ 2 := by
  have hE (t : Fin d → ℤ) (ht : t ∈ T) :
      homogErrorS w R (x + (3 : ℝ) ^ l' • fun i ↦ (t i : ℝ)) l' a σ ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (homogErrorS_nonneg hw ..) (hH t ht) 2
  have ha' (t : Fin d → ℤ) (ht : t ∈ T) :=
    perturb_elliptic_restrict ha (perturb_subcube_subset R x hl (hT ht))
  rcases hQ with ⟨hk, t, ht, z, hz, rfl⟩ | ⟨hk, hkl, z, hz, rfl, htile⟩
  · rw [ite_eq_left hk]
    refine (coarseJ_le_homogErrorS_sq hR (perturb_elliptic_restrict (ha' t ht)
      (perturb_subcube_subset R _ hk hz)) hw hσ).trans ?_
    exact (perturb_subcube_error_sq_le hR hk hz (ha' t ht) hw hσ).trans
      (mul_le_mul_of_nonneg_left (hE t ht) (by positivity))
  · rw [ite_eq_right (not_le.2 hk)]
    have h1 := Root.rootCoarseJ_level_le_matching hR (x := x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ))
      hk.le le_rfl (perturb_elliptic_restrict ha (perturb_subcube_subset R x hkl hz)) hw hσ
      (sq_nonneg H) fun y hy ↦ by
        obtain ⟨t, ht, hyt⟩ := htile y hy
        rw [hyt]
        exact hE t ht
    have h2 : (l' : ℝ) - k ≤ 0 := sub_nonpos.2 (by exact_mod_cast hk.le)
    rw [max_eq_left h2, mul_zero, Real.rpow_zero, one_mul] at h1
    refine (le_csSup ((Weighted.finite_triadicSubcubes R _ le_rfl).image _).bddAbove
      ⟨_, ⟨0, Proof.recurrence_zero_mem_cellIndex d k k, rfl⟩, ?_⟩).trans h1
    simp only [Pi.zero_apply, Int.cast_zero, show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero,
      add_zero]

/-- **Step D5.2: strict indices.** Let `v > w > 0`, `U = R(x + □_l)`, `l' ≤ l`, and let `𝒯` be a set of
subcubes of `U` of scale `l'` with `ℰ_w(P; a, σ) ≤ H` for `P ∈ 𝒯`. If the cubes of a family `𝒜` of
subcubes of `U` lie in a cube of `𝒯` or are tiled by cubes of `𝒯`, then, with the weights of
`ℰ_v(U)`, `ℰ_𝒜(a, σ)² ≤ C_{v,w} H²`. -/
theorem familyError_sq_le_of_tiled {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l l' : ℤ} (hl : l' ≤ l) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {σ v w H : ℝ} (hσ : 0 < σ) (hw : 0 < w)
    (hvw : w < v) {T : Set (Fin d → ℤ)} (hT : T ⊆ cellIndex d l' l)
    (hH : ∀ t ∈ T, homogErrorS w R (x + (3 : ℝ) ^ l' • fun i ↦ (t i : ℝ)) l' a σ ≤ H)
    {𝒜 : ℤ → Set (Set (Vec d))} (h𝒜 : ∀ k, 𝒜 k ⊆ tiledFamily R x l l' T k) :
    familyError 𝒜 (scaleWeight v l) a σ ^ 2 ≤ strictIndexConst v w * H ^ 2 := by
  have hv : 0 < v := hw.trans hvw
  have hu : 0 < v - w := sub_pos.2 hvw
  have hcv := one_sub_pos hv
  have hcu := one_sub_pos hu
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - (3 : ℝ) ^ (-(2 * v))) / (1 - (3 : ℝ) ^ (-(2 * (v - w)))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ (div_pos hcv hcu).le
  have hw0 {s : ℝ} (hs : 0 < s) (k : ℤ) : 0 ≤ scaleWeight s l k := by
    have := one_sub_pos hs
    rw [scaleWeight]
    split_ifs <;> positivity
  have h0 (k : ℤ) : 0 ≤ scaleWeight v l k * sSup ((fun Q ↦ coarseJ Q a σ) '' 𝒜 k) :=
    mul_nonneg (hw0 hv k) (Real.sSup_nonneg fun _ ⟨_, _, hQ⟩ ↦ hQ ▸ coarseJ_nonneg ..)
  have hle (k : ℤ) : scaleWeight v l k * sSup ((fun Q ↦ coarseJ Q a σ) '' 𝒜 k) ≤
      scaleWeight v l k * H ^ 2 + scaleWeight (v - w) l k * (c * H ^ 2) := by
    have h1 : sSup ((fun Q ↦ coarseJ Q a σ) '' 𝒜 k) ≤
        if k ≤ l' then (3 : ℝ) ^ (2 * w * ((l' - k : ℤ) : ℝ)) * H ^ 2 else H ^ 2 := by
      refine Real.sSup_le ?_ (by split_ifs <;> positivity)
      rintro _ ⟨Q, hQ, rfl⟩
      exact coarseJ_le_of_mem_tiledFamily hR hl ha hσ hw hT hH (h𝒜 k hQ)
    refine (mul_le_mul_of_nonneg_left h1 (hw0 hv k)).trans ?_
    split_ifs with hk
    · refine le_add_of_nonneg_of_le (mul_nonneg (hw0 hv k) (sq_nonneg H)) ?_
      have hkl := hk.trans hl
      simp only [scaleWeight, ite_eq_left hkl]
      have h2 : (3 : ℝ) ^ (-(2 * v) * ((l - k : ℤ) : ℝ)) * (3 : ℝ) ^ (2 * w * ((l' - k : ℤ) : ℝ)) ≤
          (3 : ℝ) ^ (-(2 * (v - w)) * ((l - k : ℤ) : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h3 : ((l' - k : ℤ) : ℝ) ≤ ((l - k : ℤ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      calc (1 - (3 : ℝ) ^ (-(2 * v))) * (3 : ℝ) ^ (-(2 * v) * ((l - k : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (2 * w * ((l' - k : ℤ) : ℝ)) * H ^ 2)
          = (1 - (3 : ℝ) ^ (-(2 * v))) * H ^ 2 * ((3 : ℝ) ^ (-(2 * v) * ((l - k : ℤ) : ℝ)) *
            (3 : ℝ) ^ (2 * w * ((l' - k : ℤ) : ℝ))) := by ring
        _ ≤ (1 - (3 : ℝ) ^ (-(2 * v))) * H ^ 2 * (3 : ℝ) ^ (-(2 * (v - w)) * ((l - k : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by
            rw [hc]
            field_simp
    · exact le_add_of_nonneg_right (mul_nonneg (hw0 hu k) (by positivity))
  have hsum := ((FirstOrder.foScaleWeight_hasSum hv l).mul_right (H ^ 2)).add
    ((FirstOrder.foScaleWeight_hasSum hu l).mul_right (c * H ^ 2))
  rw [familyError, Real.sq_sqrt (tsum_nonneg h0)]
  refine ((Summable.of_nonneg_of_le h0 hle hsum.summable).tsum_le_tsum hle hsum.summable).trans ?_
  rw [hsum.tsum_eq, strictIndexConst, ← hc]
  linarith

end QuenchedIntermittency.ShellTiltLaw
