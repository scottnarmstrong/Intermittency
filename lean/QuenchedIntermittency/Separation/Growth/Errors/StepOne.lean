module

public import QuenchedIntermittency.Separation.Growth.Errors.UniformError
import QuenchedIntermittency.Separation.Growth.Errors.UniformGap
import QuenchedIntermittency.Separation.Background.Errors.Event

/-! # The joint Step 1 bounds with a uniform far-shell coefficient -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root

namespace QuenchedIntermittency.Separation

/-- Step 1 with shared constants for the full, gap, top and pre-active
observation errors and a far-shell coefficient uniform in the support cutoff. The last bound is the error used in the active
comparison, including the unshifted first observation. -/
theorem qigrowA_step_one {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar C_f : ℝ}
    (hcstar : 0 < cstar) (hCf : 0 < C_f) (T : ℝ) (hT : 1 ≤ T) :
    ∃ Cfar : ℝ, 0 < Cfar ∧ ∀ A : ℕ,
    ∃ Cabs Cnear Cshift : ℝ, 0 < Cabs ∧ 0 < Cnear ∧ 0 < Cshift ∧
      ∀ Ds : ℤ, 0 < Ds → Cabs * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 / 4 →
      ∃ C_D Kmin γ₀ δ : ℝ, 0 < C_D ∧ 1 ≤ Kmin ∧ 0 < γ₀ ∧ 0 < δ ∧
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
      (∀ r, n ≤ r → r ≤ m → e r ≤ C_D * Real.sqrt γ + Cshift * X) ∧
      e m ≤ C_D * Real.sqrt γ + Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((Ls : ℝ) - A)) * X ∧
      ∀ j, 1 ≤ j → j ≤ S →
        let l := k j + Ls
        let a := k (j - 1) + Ls + 2
        let b := k j - J
        qigrowA_prefixError M ω m l γ f K (qigrowA_prefix n m Ls Ds (j - 1)) ≤
          C_D * Real.sqrt γ + Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) * X ∧
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 4 →
          ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-θ * ((r : ℝ) - a)) * e r ≤
            C_D * Real.sqrt γ + X * (Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((Ls : ℝ) - A)) +
              Cfar * (3 : ℝ) ^ (-(J : ℝ) / 2 - θ * ((b : ℝ) - a))) := by
  obtain ⟨Cf, hCf', hg⟩ := qigrowA_indexed_gap_sum hd hcstar hCf T hT
  refine ⟨Cf, hCf', fun A ↦ ?_⟩
  obtain ⟨Au, Cu, hAu, hCu, hu⟩ := qigrowA_uniform_error hd hcstar hCf T hT A
  obtain ⟨Ag, Cg, _, hCg, hg⟩ := hg A
  obtain ⟨Ap, _, Cp, _, _, hCp, hp⟩ := qigrowA_prefix_bounds hd hcstar hCf T hT A
  obtain ⟨B, γb, hB, hγb, hb⟩ := qibackA_event d hd cstar hcstar T hT
  let Cnear := max Cg Cp
  refine ⟨max Au (max Ag Ap), Cnear, Cu, hAu.trans_le (le_max_left ..),
    hCg.trans_le (le_max_left ..), hCu, ?_⟩
  intro Ds hDs hsmall
  have hgate (c : ℝ) (hc : c ≤ max Au (max Ag Ap)) :
      c * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg three_pos.le _)).trans hsmall
  obtain ⟨Du, Ku, γu, δu, hDu, _, hγu, hδu, hu⟩ := hu Ds hDs (hgate _ (le_max_left ..))
  obtain ⟨Dg, Kg, γg, δg, _, _, hγg, hδg, hg⟩ := hg Ds hDs
    (hgate _ ((le_max_left Ag Ap).trans (le_max_right ..)))
  obtain ⟨Dp, Kp, γp, δp, _, _, hγp, hδp, hp⟩ := hp Ds hDs
    (hgate _ ((le_max_right Ag Ap).trans (le_max_right ..)))
  let D := max Du (max Dg (max Dp B))
  refine ⟨D, max 1 (max Ku (max Kg Kp)), min γu (min γg (min γp γb)), min δu (min δg δp),
    hDu.trans_le (le_max_left ..), le_max_left ..,
    lt_min hγu (lt_min hγg (lt_min hγp hγb)), lt_min hδu (lt_min hδg hδp), ?_⟩
  intro γ M hM hγ K hK hδ ω hω n m Ls J r₀ hA hsupport hJ hspace hdepth hY f hf hsupp X S k e
  simp only [le_min_iff] at hγ hδ
  simp only [ge_iff_le, max_le_iff] at hK
  obtain ⟨hγu', hγg', hγp', hγb'⟩ := hγ
  obtain ⟨hδu', hδg', hδp'⟩ := hδ
  obtain ⟨hK₁, hKu, hKg, hKp⟩ := hK
  have hX : 0 ≤ X := mul_nonneg (zero_le_one.trans hK₁) (Real.sqrt_nonneg _)
  have hDle (c : ℝ) (hc : c ≤ D) : c * Real.sqrt γ ≤ D * Real.sqrt γ :=
    mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  have hDp := hDle Dp ((le_max_left Dp B).trans ((le_max_right Dg _).trans (le_max_right Du _)))
  have hnear (z : ℝ) : Cp * (3 : ℝ) ^ z * X ≤ Cnear * (3 : ℝ) ^ z * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Cg Cp)
      (Real.rpow_nonneg three_pos.le _)) hX
  have hup := hu γ M hM hγu' K hKu hδu' ω hω n m Ls r₀ hA hsupport (by omega) hdepth hY f hf hsupp
  have hgap := hg γ M hM hγg' K hKg hδg' ω hω n m Ls J r₀
    hA hsupport hJ hspace hdepth hY f hf hsupp
  obtain ⟨hprefix, htop⟩ := hp γ M hM hγp' K hKp hδp'
    ω hω n m Ls r₀ hA hsupport hdepth hY f hf hsupp
  refine ⟨fun r hn hm ↦ (hup r hn hm).trans (add_le_add (hDle _ (le_max_left ..)) le_rfl),
    (htop (by have := Int.natCast_nonneg A; omega)).trans (add_le_add hDp (hnear _)), ?_⟩
  intro j hj hjS l a b
  refine ⟨?_, fun θ hθ hθ' ↦ (hgap j hj hjS θ hθ hθ').trans ?_⟩
  · obtain ⟨_, hn, _, hm⟩ := qigrowA_endpoints hDs hdepth
    change n ≤ k 0 at hn
    change k S + Ls + 2 = m at hm
    have hmono := (qigrowA_index_strictMono n m Ls hDs).monotone
    have hkm : k j ≤ k S := hmono hjS
    have hkn : k 0 ≤ k j := hmono (show 0 ≤ j by omega)
    have hLs : 0 ≤ Ls := (Int.natCast_nonneg A).trans hA
    have hlm : l ≤ m := by dsimp only [l]; omega
    by_cases hj₁ : j = 1
    · have hnil : qigrowA_prefix n m Ls Ds (j - 1) = ∅ := by simp [hj₁, qigrowA_prefix]
      rw [hnil, qigrowA_prefixError_empty]
      have h := (hb γ M hM hγb' ω hω n m (by omega) hY).1 l (by dsimp only [l]; omega) hlm
      exact h.trans ((hDle B ((le_max_right Dp B).trans ((le_max_right Dg _).trans (le_max_right Du _)))).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hCg.le.trans (le_max_left ..))
          (Real.rpow_nonneg three_pos.le _)) hX)))
    · have hstep : k j = k (j - 1) + Ds := by
        simpa only [sub_add_cancel] using qigrowA_index_succ n m Ls Ds (j - 1)
      have hdecay := (hprefix (j - 1) (by omega) (by omega)).2 l
        (show k (j - 1) + A ≤ l by dsimp only [l]; omega) hlm
        (show l ≤ k (j - 1) + A + 2 * Ds by dsimp only [l]; omega)
      refine hdecay.trans (add_le_add hDp ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hCp.le) hX).trans
          (hnear _)))
      have hc : (Ds : ℝ) ≤ (l : ℝ) - (k (j - 1) + (A : ℤ) : ℤ) := by
        exact_mod_cast (show Ds ≤ l - (k (j - 1) + (A : ℤ)) by dsimp only [l]; omega)
      linarith only [hc]
  · gcongr
    · exact (le_max_left Dg _).trans (le_max_right Du _)
    · exact le_max_left Cg Cp

end QuenchedIntermittency.Separation
