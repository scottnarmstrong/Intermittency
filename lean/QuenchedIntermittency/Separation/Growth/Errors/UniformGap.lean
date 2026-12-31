module

public import QuenchedIntermittency.Separation.Growth.Errors.Prefix
import QuenchedIntermittency.Separation.Background.Errors.Event
import QuenchedIntermittency.Separation.Growth.Errors.Gap

/-! # The weighted error sum between active shells -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open AnomalousScaling

namespace QuenchedIntermittency.Separation

/-- The second bound of (e.sep.sums). The far-shell coefficient is uniform in the support cutoff, and
only the background coefficient may grow with the spacing. The initial gap uses the unshifted background estimate. -/
theorem qigrowA_indexed_gap_sum {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar C_f : ℝ}
    (hcstar : 0 < cstar) (hCf : 0 < C_f) (T : ℝ) (hT : 1 ≤ T) :
    ∃ Cfar : ℝ, 0 < Cfar ∧ ∀ A : ℕ,
    ∃ Cabs Cnear : ℝ, 0 < Cabs ∧ 0 < Cnear ∧
      ∀ Ds : ℤ, 0 < Ds → Cabs * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 / 4 →
      ∃ C_D Kmin γ₀ δ : ℝ, 0 < C_D ∧ 0 < Kmin ∧ 0 < γ₀ ∧ 0 < δ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ K ≥ Kmin, K * Real.sqrt γ ≤ δ →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (n m Ls J r₀ : ℤ), (A : ℤ) ≤ Ls → r₀ + 2 ≤ A → 2 ≤ J →
      Ls + J + 2 ≤ Ds → Ls + 2 + Ds ≤ m - n →
      (∀ i ≤ m + qibDs d, QibYBound M ω T n i) →
      ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
      let X := K * Real.sqrt γ
      let S := qigrowA_count n m Ls Ds
      let k := qigrowA_index n m Ls Ds
      let e (r : ℤ) := qigrowA_error M ω m r γ f K (qigrowA_prefix n m Ls Ds S)
      ∀ j, 1 ≤ j → j ≤ S →
      let a := k (j - 1) + Ls + 2
      let b := k j - J
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 4 →
        ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-θ * ((r : ℝ) - a)) * e r ≤
          C_D * Real.sqrt γ + X *
            (Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((Ls : ℝ) - A)) +
              Cfar * (3 : ℝ) ^ (-(J : ℝ) / 2 - θ * ((b : ℝ) - a))) := by
  obtain ⟨C, P, γg, hC, hP, hγg, hGap⟩ := qigrowA_gap_error hd hcstar hCf
  obtain ⟨B, γb, hB, hγb, hBackground⟩ := qibackA_event d hd cstar hcstar T hT
  let R (t : ℝ) := (1 - (3 : ℝ) ^ (-t))⁻¹
  have hR {t : ℝ} (ht : 0 < t) : 0 < R t :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht)))
  refine ⟨C * P * R (1 / 4), mul_pos (mul_pos hC hP) (hR (by norm_num)), ?_⟩
  intro A
  obtain ⟨Cabs, _, C₁, hAbs, _, h₁, hPrefix⟩ := qigrowA_prefix_bounds hd hcstar hCf T hT A
  refine ⟨Cabs, C * C₁ * R (1 / 64), hAbs, mul_pos (mul_pos hC h₁) (hR (by norm_num)), ?_⟩
  intro Ds hDs habs
  obtain ⟨D, K₀, γp, δp, hD, hK₀, hγp, hδp, hPrefix⟩ := hPrefix Ds hDs habs
  let L := max B D
  let Q := L + C₁ + P
  have hL : 0 < L := hD.trans_le (le_max_right ..)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨C * L * ((Ds : ℝ) + 1), max 1 K₀, min γp (min γg γb), min δp Q⁻¹,
    mul_pos (mul_pos hC hL) (by positivity), hK₀.trans_le (le_max_right ..),
    lt_min hγp (lt_min hγg hγb), lt_min hδp (inv_pos.mpr hQ), ?_⟩
  intro γ M hM hγ K hK hδ ω hω n m Ls J r₀ hA hsupport hJ hspace hdepth hY f hf hsupp X S k e
    j hj hjS a b θ hθ hθ'
  have hK₁ : 1 ≤ K := (le_max_left ..).trans hK
  have hX : 0 ≤ X := mul_nonneg (zero_le_one.trans hK₁) (Real.sqrt_nonneg _)
  have hγ' := le_min_iff.mp hγ
  have hγ'' := le_min_iff.mp hγ'.2
  obtain ⟨_, hn, _, hm⟩ := qigrowA_endpoints hDs hdepth
  change n ≤ k 0 at hn
  change k S + Ls + 2 = m at hm
  have hstep : k j = k (j - 1) + Ds := by
    simpa only [sub_add_cancel] using qigrowA_index_succ n m Ls Ds (j - 1)
  have hmono : StrictMono k := qigrowA_index_strictMono n m Ls hDs
  have hkm := hmono.monotone hjS
  have hkn := hmono.monotone (show 0 ≤ j - 1 by omega)
  have hLs : 0 ≤ Ls := (Int.natCast_nonneg A).trans hA
  have hab : a ≤ b := by dsimp only [a, b]; omega
  have hna : n ≤ a := by dsimp only [a]; omega
  have hbm : b ≤ m := by dsimp only [b]; omega
  have hbg := (hBackground γ M hM hγ''.2 ω hω n m (hna.trans (hab.trans hbm)) hY).1
  have hp := (hPrefix γ M hM hγ'.1 K ((le_max_right ..).trans hK)
    (hδ.trans (min_le_left ..)) ω hω n m Ls r₀ hA hsupport hdepth hY f hf hsupp).1
  let i := k (j - 1) + A
  let I := qigrowA_prefix n m Ls Ds (j - 1)
  let U := (Finset.Icc j S).image k
  have hunion : I ∪ U = qigrowA_prefix n m Ls Ds S := by
    dsimp only [I, U, qigrowA_prefix, k]
    rw [← Finset.image_union]
    congr 1
    ext q
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hu (q : ℤ) (hq : q ∈ U) : k j ≤ q := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hmono.monotone (Finset.mem_Icc.mp hp).1
  have hsmall : Q * X ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hδ.trans (min_le_right ..)) hQ.le).trans_eq (mul_inv_cancel₀ hQ.ne')
  have hpoint : ∀ r ∈ Finset.Icc a b, e r ≤
      C * L * Real.sqrt γ +
        C * C₁ * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i)) * X +
        C * P * (3 : ℝ) ^ (-((k j : ℝ) - r) / 2) * X := by
    intro r hr
    have ⟨har, hrb⟩ := Finset.mem_Icc.mp hr
    have ⟨hbelow, habove⟩ := qigrowA_gap_indices n m Ls (j := j) (A₀ := A) (J := J)
      hDs (by have := Int.natCast_nonneg A; omega) hA (by omega) (by
        change k (j - 1) + Ls ≤ r
        dsimp only [a] at har
        omega) hrb
    have hI : ∀ q ∈ I, q ≤ r := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hh := hbelow p (Finset.mem_Icc.mp hp).2
      have := Int.natCast_nonneg A
      omega
    have hir : i ≤ r := hbelow (j - 1) le_rfl
    have hrk : r < k j := (habove j le_rfl).1
    let v := (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i))
    let w := (3 : ℝ) ^ (-((k j : ℝ) - r) / 2)
    have hv : 0 ≤ v := Real.rpow_nonneg three_pos.le _
    have hv₁ : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr (Int.cast_le.mpr hir)))
    have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (Int.cast_le.mpr hrk.le))) (by norm_num))
    have hE : qigrowA_prefixError M ω m r γ f K I ≤ L * Real.sqrt γ + C₁ * v * X := by
      by_cases hj₁ : j = 1
      · have hI₀ : I = ∅ := by simp [I, qigrowA_prefix, hj₁]
        rw [hI₀, qigrowA_prefixError_empty]
        exact ((hbg r (hna.trans har) (hrb.trans hbm)).trans
          (mul_le_mul_of_nonneg_right (le_max_left B D) (Real.sqrt_nonneg _))).trans
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg h₁.le hv) hX))
      · have h := (hp (j - 1) (by omega) (by omega)).2 r hir (hrb.trans hbm)
          (by
            change r ≤ i + 2 * Ds
            dsimp only [i, b] at *
            have := Int.natCast_nonneg A
            omega)
        exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right B D)
          (Real.sqrt_nonneg _)) le_rfl)
    have hgap := hGap γ M hM hγ''.1 K (zero_le_one.trans hK₁) f hf ω m r I U hI (k j) hrk hu
    change qigrowA_prefixError M ω m r γ f K I + P * X * w ≤ 1 →
      qigrowA_error M ω m r γ f K (I ∪ U) ≤ C * _ at hgap
    rw [hunion] at hgap
    have hbound : L * Real.sqrt γ + C₁ * v * X + P * X * w ≤ Q * X := by
      have hLX := mul_le_mul_of_nonneg_left ((one_mul (Real.sqrt γ)).symm.le.trans (mul_le_mul_of_nonneg_right hK₁ (Real.sqrt_nonneg _))) hL.le
      have hV := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₁.le hv₁) hX
      have hW := mul_le_of_le_one_right (mul_nonneg hP.le hX) hw₁
      dsimp only [Q]
      linarith only [hLX, hV, hW]
    exact (hgap ((add_le_add hE (le_refl (P * X * w))).trans (hbound.trans hsmall))).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hE (le_refl (P * X * w))) hC.le).trans_eq (by ring))
  have hs := qigrowA_gap_sum hθ hθ' (show 0 ≤ C * C₁ * X by positivity)
    (show 0 ≤ C * P * X by positivity) (show 0 ≤ C * L * Real.sqrt γ by positivity)
    (e := e) (a := a) (b := b) (i := i) (k := k j) (fun r hr ↦ (hpoint r hr).trans_eq (by ring))
  have hcard : ((Finset.Icc a b).card : ℝ) ≤ (Ds : ℝ) + 1 := by
    rw [Int.card_Icc]
    exact_mod_cast (show (((b + 1 - a).toNat : ℤ)) ≤ Ds + 1 by dsimp only [a, b] at *; omega)
  have hai : (a : ℝ) - i = (Ls : ℝ) + 2 - A := by dsimp only [a, i]; push_cast; ring
  have hkb : (k j : ℝ) - b = J := by dsimp only [b]; push_cast; ring
  refine hs.trans ?_
  rw [hai, hkb]
  have hnear := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (show -(1 / 64 : ℝ) * ((Ls : ℝ) + 2 - A) ≤ -(1 / 64 : ℝ) * ((Ls : ℝ) - A) by ring_nf; linarith)
  change _ ≤ _
  calc
    _ ≤ (C * L * Real.sqrt γ) * ((Ds : ℝ) + 1) +
        C * C₁ * X * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((Ls : ℝ) - A)) * R (1 / 64) +
        C * P * X * (3 : ℝ) ^ (-(J : ℝ) / 2 - θ * ((b : ℝ) - a)) * R (1 / 4) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hcard (show 0 ≤ C * L * Real.sqrt γ by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnear (show 0 ≤ C * C₁ * X by positivity))
          (hR (t := 1 / 64) (by norm_num)).le)) le_rfl
    _ = _ := by ring

end QuenchedIntermittency.Separation
