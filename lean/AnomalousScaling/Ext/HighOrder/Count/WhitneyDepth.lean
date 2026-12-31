module

public import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.CountGeo.Summation

/-! # Whitney summation with a lower bound on the depth of a contribution

The last step of *Quenched intermittency*, Step 5c, sums the fine-cutoff and remaining leaves with
different budgets. The gap between the output weight exponent and the leaf growth exponent is
retained in the contribution of the latter leaves.
-/

public section

open Homogenization
open scoped ENNReal

namespace AnomalousScaling

private theorem whitney_depth_geometric {p v : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1)
    (hv : 0 ≤ v) (hv₁ : v < 1) (N : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (∑' (n : ℕ) (m : ℕ), if N ≤ n + m then ENNReal.ofReal (A * p ^ (n + m) * v ^ m) else 0)
      ≤ ENNReal.ofReal (A * p ^ N * (1 - p)⁻¹ * (1 - v)⁻¹) := by
  let g (k m : ℕ) := if N ≤ k then ENNReal.ofReal (A * p ^ k * v ^ m) else 0
  let f (z : ℕ × ℕ) := (z.1 + z.2, z.2)
  have hi : Function.Injective f := by
    rintro ⟨n, m⟩ ⟨n', m'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (by dsimp [f] at h₁ h₂; omega) h₂
  rw [← ENNReal.tsum_prod]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hi (fun z ↦ g z.1 z.2)).trans ?_
  rw [ENNReal.tsum_prod']
  have hinner (k : ℕ) : (∑' m, g k m) ≤
      if N ≤ k then ENNReal.ofReal (A * p ^ k * (1 - v)⁻¹) else 0 := by
    by_cases h : N ≤ k
    · simpa only [g, ite_eq_left h] using
        (tsum_ofReal_geometric_le (mul_nonneg hA (pow_nonneg hp k)) hv hv₁
          (f := fun m ↦ ENNReal.ofReal (A * p ^ k * v ^ m)) (fun _ ↦ le_rfl))
    · simp only [g, ite_eq_right h, tsum_zero, le_refl]
  refine (ENNReal.tsum_le_tsum hinner).trans ?_
  let e : ℕ ≃ Set.Ici N :=
    { toFun := fun k ↦ ⟨N + k, Nat.le_add_right ..⟩
      invFun := fun k ↦ k - N
      left_inv := fun k ↦ by change N + k - N = k; omega
      right_inv := fun k ↦ Subtype.ext (by
        have hk : N ≤ (k : ℕ) := k.property
        change N + ((k : ℕ) - N) = k
        omega) }
  have heu (k : ℕ) : (e k : ℕ) = N + k := rfl
  have he := (e.tsum_eq (fun k : Set.Ici N ↦ ENNReal.ofReal (A * p ^ (k : ℕ) * (1 - v)⁻¹))).symm
  have he' : (∑' k : ℕ, if N ≤ k then ENNReal.ofReal (A * p ^ k * (1 - v)⁻¹) else 0) =
      (∑' k : ℕ, ENNReal.ofReal (A * p ^ (N + k) * (1 - v)⁻¹)) := by
    simpa only [Set.indicator, Set.mem_Ici, heu] using
      ((tsum_subtype (Set.Ici N) (fun k : ℕ ↦ ENNReal.ofReal (A * p ^ k * (1 - v)⁻¹))).symm.trans he)
  rw [he']
  refine (tsum_ofReal_geometric_le (B := A * p ^ N * (1 - v)⁻¹) (ρ := p) (by positivity)
    hp hp₁ (fun k ↦ ?_)).trans_eq ?_
  · apply ENNReal.ofReal_le_ofReal
    rw [pow_add]
    exact le_of_eq (by ring)
  · congr 1
    ring

/-- Summing a leaf response bound with growth exponent `e` and an additional
contribution supported at depth at least `N` retains the full gain
`3 ^ (-(2 * out - e) * N)` for that contribution. -/
theorem pre_count_error_le_of_whitney_depth (d : ℕ) [NeZero d] (Cd : ℝ) (hCd : 100 ≤ Cd)
    (out e : ℝ) (hout : 0 < out) (he : e < 2 * out) (hd : 2 * out < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : Finset ℤ) (x : Vec d) (l : ℤ)
      (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ b : CoeffField d,
        IsUniformlyElliptic (rotCube R (pathCentre T l x) l) b → ∀ σ : ℝ, 0 < σ →
        ∀ H A : ℝ, 0 ≤ H → 0 ≤ A → ∀ N : ℕ,
          (∀ ι ≤ l, ∀ k : ℤ, ∀ y ∈ whitneyCentres Cd T x ι k,
            cube y k ⊆ cube (pathCentre T l x) l →
            coarseJ (rotCube R y k) b σ ≤
              (H + if (N : ℤ) ≤ l - k then A else 0) * (3 : ℝ) ^ (e * ((l : ℝ) - k))) →
          homogErrorS out R (pathCentre T l x) l b σ ^ 2 ≤
            C * (H + A * (3 : ℝ) ^ (-(2 * out - e) * (N : ℝ))) := by
  obtain ⟨C₀, hC₀, hwh⟩ := pre_whitney d Cd hCd
  let p := (3 : ℝ) ^ (e - 2 * out)
  let v := (3 : ℝ) ^ (2 * out - d)
  let q := (3 : ℝ) ^ (-(2 * out))
  have hp : 0 ≤ p := Real.rpow_nonneg (by norm_num) _
  have hv : 0 ≤ v := Real.rpow_nonneg (by norm_num) _
  have hp₁ : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 he)
  have hv₁ : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 hd)
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hout])
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  let B := (1 - q) * C₀ * (1 - p)⁻¹ * (1 - v)⁻¹
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.2 hq₁).le (zero_le_one.trans hC₀))
      (inv_nonneg.2 (sub_pos.2 hp₁).le)) (inv_nonneg.2 (sub_pos.2 hv₁).le)
  refine ⟨max 1 B, le_max_left .., fun T x l R hR b hb σ hσ H A hH hA N hleaf ↦ ?_⟩
  let x₀ := pathCentre T l x
  let M (n : ℕ) := sSup ((fun Q ↦ coarseJ Q b σ) '' triadicSubcubes R x₀ l (l - n))
  let L (n m : ℕ) := (H + if N ≤ n + m then A else 0) *
    (3 : ℝ) ^ (e * ((n : ℝ) + m))
  have hre (n : ℕ) : (3 : ℝ) ^ (-(2 * out) * (n : ℝ)) = q ^ n := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast (by norm_num)]
  have hmax (n : ℕ) : ENNReal.ofReal (M n) ≤ ENNReal.ofReal C₀ *
      ∑' m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * m))) * ENNReal.ofReal (L n m) := by
    let U := ENNReal.ofReal C₀ *
      ∑' m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * m))) * ENNReal.ofReal (L n m)
    change ENNReal.ofReal (M n) ≤ U
    by_cases hfin : U = ∞
    · rw [hfin]
      exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro _ ⟨Q, ⟨z, hz, rfl⟩, rfl⟩
    have hsub := cube_add_cell_subset x₀ (show l - (n : ℤ) ≤ l by omega) hz
    have h := hwh T x l (l - n) (by omega) z hz R hR b hb σ hσ
    refine (ENNReal.ofReal_le_iff_le_toReal hfin).1 (h.trans ?_)
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro m
    apply mul_le_mul_right
    refine iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun ⟨ι, hι, hW⟩ ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    refine (hleaf ι hι _ y hW (hy.trans hsub)).trans_eq ?_
    dsimp only [L]
    simp only [show (N : ℤ) ≤ l - (l - (n : ℤ) - m) ↔ N ≤ n + m by omega]
    congr 3
    push_cast
    ring
  have hsum := hasSum_homogErrorS_sq hR hb hout hσ
  -- Apply the Whitney comparison to each of the output subcube levels.
  have hM (n : ℕ) : 0 ≤ M n := by
    apply Real.sSup_nonneg
    rintro _ ⟨Q, _, rfl⟩
    exact coarseJ_nonneg ..
  have hrewrite (n m : ℕ) :
      q ^ n * (3 : ℝ) ^ (-((d : ℤ) * m)) * L n m =
        (H + if N ≤ n + m then A else 0) * p ^ (n + m) * v ^ m := by
    have hex : q ^ n * (3 : ℝ) ^ (-((d : ℤ) * m)) * (3 : ℝ) ^ (e * ((n : ℝ) + m)) =
        p ^ (n + m) * v ^ m := by
      dsimp only [p, v, q]
      rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    dsimp only [L]
    calc
      _ = (H + if N ≤ n + m then A else 0) *
          (q ^ n * (3 : ℝ) ^ (-((d : ℤ) * m)) * (3 : ℝ) ^ (e * ((n : ℝ) + m))) := by ring
      _ = _ := by rw [hex, mul_assoc]
  have hsum' := ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℕ ↦
    (1 - q) * (3 : ℝ) ^ (-(2 * out) * (n : ℝ)) * M n)
    (fun n ↦ mul_nonneg (mul_nonneg (sub_pos.2 hq₁).le (Real.rpow_nonneg (by norm_num) _))
      (hM n)) hsum.summable
  rw [hsum.tsum_eq] at hsum'
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  rw [hsum']
  simp_rw [hre, ENNReal.ofReal_mul (mul_nonneg (sub_pos.2 hq₁).le (pow_nonneg hq _))]
  have hh (n : ℕ) : ENNReal.ofReal ((1 - q) * q ^ n) * ENNReal.ofReal (M n) ≤
      ENNReal.ofReal ((1 - q) * C₀) * ∑' m : ℕ,
        ENNReal.ofReal ((H + if N ≤ n + m then A else 0) * p ^ (n + m) * v ^ m) := by
    refine (mul_le_mul_right (hmax n) _).trans_eq ?_
    simp_rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (sub_pos.2 hq₁).le (pow_nonneg hq _)),
      ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 - q) * q ^ n * C₀),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 - q) * C₀)]
    congr 1
    rw [show (1 - q) * q ^ n * C₀ * ((3 : ℝ) ^ (-((d : ℤ) * m)) * L n m) =
      (1 - q) * C₀ * (q ^ n * (3 : ℝ) ^ (-((d : ℤ) * m)) * L n m) by ring, hrewrite]
  refine (ENNReal.tsum_le_tsum hh).trans ?_
  rw [ENNReal.tsum_mul_left]
  have hsplit (n m : ℕ) :
      ENNReal.ofReal ((H + if N ≤ n + m then A else 0) * p ^ (n + m) * v ^ m) =
        (if (0 : ℕ) ≤ n + m then ENNReal.ofReal (H * p ^ (n + m) * v ^ m) else 0) +
        (if N ≤ n + m then ENNReal.ofReal (A * p ^ (n + m) * v ^ m) else 0) := by
    rw [ite_eq_left (Nat.zero_le _)]
    split_ifs with h
    · rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    · rw [add_zero, add_zero]
  simp_rw [hsplit, ENNReal.tsum_add]
  refine (mul_le_mul_right (add_le_add
    (whitney_depth_geometric hp hp₁ hv hv₁ 0 hH)
    (whitney_depth_geometric hp hp₁ hv hv₁ N hA)) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpN : p ^ N = (3 : ℝ) ^ (-(2 * out - e) * (N : ℝ)) := by
    dsimp [p]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  rw [pow_zero, mul_one, ← hpN]
  calc
    _ = B * (H + A * p ^ N) := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end AnomalousScaling
