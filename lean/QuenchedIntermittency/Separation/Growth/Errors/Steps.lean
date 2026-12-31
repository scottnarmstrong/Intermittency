module

public import QuenchedIntermittency.Separation.Growth.Errors.UniformError
public import QuenchedIntermittency.Separation.Growth.Errors.Active
public import QuenchedIntermittency.Separation.DirField.Strain
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import QuenchedIntermittency.Separation.Growth.Errors.Amplitude
import QuenchedIntermittency.Separation.Growth.Errors.StepOne
import AnomalousScaling.Prelim.Count.Diffusivity
import IntermittentField.Exponents.Conventions.Real

/-! # The joint estimates of Proposition 10.3, Steps 1–2 -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Prelim AnomalousScaling.TwoLevel IntermittentField

namespace QuenchedIntermittency.Separation

/-- On the good background, the same Cameron–Martin direction gives the
full, top and gap error estimates and the active-shell strain gain. -/
theorem qigrowA_steps_one_two (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar cG κ T Cf : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ) (hT : 1 ≤ T) (hCf : 0 < Cf) :
    ∃ (C Cfar : ℝ), 0 < C ∧ 0 < Cfar ∧
    ∀ (r₀ : ℤ), 0 ≤ r₀ → ∀ A : ℕ, r₀ + 2 ≤ A →
    ∃ Cabs Cnear Cshift : ℝ, 0 < Cabs ∧ 0 < Cnear ∧ 0 < Cshift ∧
    ∀ (L J : ℤ) (_hAL : (A : ℤ) ≤ L) (_hL : r₀ + 3 ≤ L) (_hJ : 2 ≤ J),
    ∃ C_J : ℝ, 0 < C_J ∧
    ∀ (Ds : ℤ) (hDs : 0 < Ds), L + J + 2 ≤ Ds → Cabs * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 / 4 →
    ∃ C_D Kmin : ℝ, 0 < C_D ∧ 1 ≤ Kmin ∧
    ∀ K ≥ Kmin, ∀ Cmol ≥ 0, ∃ γK : ℝ, 0 < γK ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γK →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (f : ShellField d), tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
    (∀ x, shellWeight 0 f x ≤ Cf) →
    (∀ ξ : Vec d, ∃ w : H10Function (cube (0 : Vec d) L),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
        w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
      cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
        Cf * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
      let V := cube (0 : Vec d) (-J)
      let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
        (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
      vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
        (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
        affineExcessScaled (-J) V u.toFun ≤
        Cf * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
          vecNorm ξ) →
      ∀ (n m : ℤ) (hdepth : L + 2 + Ds ≤ m - n),
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → (∀ i ≤ m + qibDs d, QibYBound M ω T n i) →
      let X := K * Real.sqrt γ
      let S := qigrowA_count n m L Ds
      let k := qigrowA_index n m L Ds
      let I := qigrowA_prefix n m L Ds S
      let err (r : ℤ) := qigrowA_error M ω m r γ f K I
      (∀ r, n ≤ r → r ≤ m → err r ≤ C_D * Real.sqrt γ + Cshift * X) ∧
      err m ≤ C_D * Real.sqrt γ + Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - A)) * X ∧
      ∀ (j : ℤ) (hj : 1 ≤ j) (hjS : j ≤ S),
      let a := k (j - 1) + L + 2
      let b := -J + k j
      let l := L + k j
      let η := K * (3 : ℝ) ^ (γ * (k j : ℝ)) / sigmaBar M l
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 4 →
        ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-θ * ((r : ℝ) - a)) * err r ≤ C_D * Real.sqrt γ +
          X * (Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - A)) +
            Cfar * (3 : ℝ) ^ (-(J : ℝ) / 2 - θ * ((b : ℝ) - a)))) ∧
      ((1 / 2 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * X ≤ η ∧ η ≤ 2 * cstar ^ (-(1 / 2 : ℝ)) * X) ∧
      ∀ (u : H1Function (cube (0 : Vec d) m)),
      IsDivFormWeakSolutionOn (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) (cube 0 m) u 0 →
      ∀ e : Vec d, vecNorm e = 1 →
      let up := u.restrict (cube_isDomain 0 (l + 2)).1 (compare_cube_mono 0 (by
        have htop : k S + L + 2 = m := (qigrowA_endpoints hDs hdepth).2.2.2
        have hmono : k j ≤ k S := (qigrowA_index_strictMono n m L hDs).monotone hjS
        dsimp only [l]; omega))
      let v := up.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (by omega))
      let vi := v.restrict (cube_isDomain 0 b).1 (compare_cube_mono 0 (by dsimp only [b, l]; omega))
      let ξ := affineSlope (cube 0 l) (cube_isDomain 0 l) (v.memL2.toLp v.toFun)
      let α := vecDot e ξ
      let dj := affineExcessScaled (l + 2) (cube 0 (l + 2)) up.toFun / α
      0 < α → vecNorm (ξ - α • e) ≤ α / 4 → dj ≤ X → X ≤ 1 →
      let ϖ := (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) +
        ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J))
      ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ C_J * (C_D * Real.sqrt γ +
        Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) * X + X ^ 2 + (3 : ℝ) ^ (-(Ds : ℝ) / 2) * X) ∧
      vecNorm (affineSlope (cube 0 b) (cube_isDomain 0 b) (vi.memL2.toLp vi.toFun) -
        (ξ + η • matVecMul (qidirB_strain d cG) ξ)) + affineExcessScaled b (cube 0 b) vi.toFun ≤
          (C * dj + C * X * ϖ + C_J * ε) * α := by
  let Q := 2 * cstar ^ (-(1 / 2 : ℝ))
  obtain ⟨C, γd, hC, hγd, hAct⟩ := qigrowA_active_shell hd hc.1 hCf (mul_pos two_pos (Real.rpow_pos_of_pos hc.1 _))
  obtain ⟨R, γr, hR, hγr, _, hRat⟩ := pre_count_diffusivity d cstar hc.1
  obtain ⟨γlog, hγlog, hlog⟩ := exconv_small_sqrt_mul_log R
  obtain ⟨Cfar, hCfar, hStep⟩ := qigrowA_step_one hd hc.1 hCf T hT
  refine ⟨C, Cfar, hC, hCfar, fun r₀ hr₀ A hA₀ ↦ ?_⟩
  obtain ⟨Ca, Cn, Cs, hCa, hCn, hCs, hStep⟩ := hStep A
  refine ⟨Ca, Cn, Cs, hCa, hCn, hCs, fun L J hAL hL hJ ↦ ?_⟩
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨CJ, δa, hCJ, hδa, hAct⟩ := hAct L J hL₁ hJ
  refine ⟨CJ, hCJ, fun Ds hDs hspace hgate ↦ ?_⟩
  obtain ⟨CD, Kmin, γs, δs, hCD, hKm, hγs, hδs, hStep⟩ := hStep Ds hDs hgate
  refine ⟨CD, Kmin, hCD, hKm, fun K hK Cmol hmol ↦ ?_⟩
  obtain ⟨γa, hγa, hAmp⟩ := qigrowA_amplitude d hd cstar κ hc hκ L (by omega) Cmol hmol
  have hK₁ : 1 ≤ K := hKm.trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  let D := CD + Cs + Cn
  have hD : 0 < D := by dsimp only [D]; positivity
  let δ := min δs (min δa D⁻¹)
  have hδ : 0 < δ := lt_min hδs (lt_min hδa (inv_pos.mpr hD))
  refine ⟨min γs (min γd (min γa (min γr (min γlog (min ((δ / K) ^ 2) ((2 * R)⁻¹ ^ 2)))))),
    lt_min hγs (lt_min hγd (lt_min hγa (lt_min hγr (lt_min hγlog (lt_min (by positivity) (by positivity)))))), ?_⟩
  intro γ hγ hγK M hM hRot f hsupp hf hw
  simp only [le_min_iff] at hγK
  obtain ⟨hγs', hγd', hγa', hγr', hγlog', hγX, hγR⟩ := hγK
  intro n m hdepth hmol' ω hω hY X S k I err
  have hx : X ≤ δ := by
    have hh := Real.sqrt_le_sqrt hγX
    rw [Real.sqrt_sq (div_nonneg hδ.le hK₀.le)] at hh
    exact (mul_le_mul_of_nonneg_left hh hK₀.le).trans_eq (mul_div_cancel₀ _ hK₀.ne')
  have hx₀ : 0 ≤ X := mul_nonneg hK₀.le (Real.sqrt_nonneg _)
  have hgx : Real.sqrt γ ≤ X := le_mul_of_one_le_left (Real.sqrt_nonneg _) hK₁
  have hsmall : D * X ≤ 1 := (mul_le_mul_of_nonneg_left
    (hx.trans ((min_le_right δs _).trans (min_le_right δa D⁻¹))) hD.le).trans_eq (mul_inv_cancel₀ hD.ne')
  obtain ⟨hfull, htop, hsteps⟩ := hStep γ M hM hγs' K hK (hx.trans (min_le_left ..))
    ω hω n m L J r₀ hAL hA₀ hJ hspace hdepth hY f hf hsupp
  refine ⟨hfull, htop, ?_⟩
  intro j hj hjS a b l η
  have hmono : StrictMono k := qigrowA_index_strictMono n m L hDs
  obtain ⟨_, hn, _, hm⟩ := qigrowA_endpoints hDs hdepth
  change n ≤ k 0 at hn
  change k S + L + 2 = m at hm
  have hkS := hmono.monotone hjS
  have hk₀ := hmono.monotone (show 0 ≤ j by omega)
  have hl : n + 2 ≤ l := by dsimp only [l]; omega
  have hlm : l + 2 ≤ m := by dsimp only [l]; omega
  have hη := hAmp γ M hγ hγa' hM hRot n (k j) (by simpa only [l, add_comm L] using hl) hmol' K hK₀.le
  rw [add_comm (k j) L] at hη
  obtain ⟨hprefix, hgap⟩ := hsteps j hj hjS
  have hb : b = k j - J := by dsimp only [b]; omega
  refine ⟨fun θ hθ hθ' ↦ hb.symm ▸ hgap θ hθ hθ', hη, ?_⟩
  intro u hu e he up v vi ξ α dj hα hcone hdj hX₁ ϖ
  let P := qigrowA_prefix n m L Ds (j - 1)
  change qigrowA_prefixError M ω m (k j + L) γ f K P ≤ _ at hprefix
  rw [add_comm (k j) L] at hprefix
  let O := (Finset.Icc (j + 1) S).image k
  have hO (q : ℤ) (hq : q ∈ O) : k j + Ds ≤ q := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    change qigrowA_index n m L Ds j + Ds ≤ _
    rw [← qigrowA_index_succ]
    exact hmono.monotone (Finset.mem_Icc.mp hi).1
  have hP (q : ℤ) (hq : q ∈ P) : q < k j := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact hmono (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hI : P ∪ ({k j} ∪ O) = I := by
    dsimp only [P, O, I, qigrowA_prefix]
    rw [← Finset.image_singleton, ← Finset.image_union, ← Finset.image_union]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hRσ : sigmaBar M (l + 2) ≤ 2 * sigmaBar M l := by
    have hs := (hRat γ M hM hγr' (l + 2) (l + 2) le_rfl).2.2
    rw [add_sub_cancel_right, sub_self, mul_zero, Real.rpow_zero, mul_one, mul_add] at hs
    have ht := Real.sqrt_le_sqrt hγR
    rw [Real.sqrt_sq (by positivity : 0 ≤ (2 * R)⁻¹)] at ht
    have hr := mul_le_mul_of_nonneg_left ht (zero_le_one.trans hR)
    have hhalf : R * (2 * R)⁻¹ = 1 / 2 := by field_simp [show R ≠ 0 by positivity]
    rw [hhalf] at hr
    have hb := (le_abs_self _).trans hs
    apply (div_le_iff₀ (Annealed.sigmaBar M l).2).mp
    change sigmaBar M (l + 2) / sigmaBar M l ≤ 2
    rw [mul_one, mul_add] at hb
    have hg := hlog γ hγ hγlog'
    rw [mul_assoc] at hg
    linarith only [hb, hr, hg]
  have hunit (q : ℝ) (hq : q ≤ Cs + Cn) : CD * Real.sqrt γ + q * X ≤ 1 := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hgx hCD.le) (mul_le_mul_of_nonneg_right hq hx₀)).trans ?_
    exact (le_of_eq (by dsimp only [D]; ring)).trans hsmall
  have hcfull (r : ℤ) (hnr : n ≤ r) (hrm : r ≤ m) : err r ≤ 1 :=
    (hfull r hnr hrm).trans (hunit Cs (le_add_of_nonneg_right hCn.le))
  have hdecay : (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by exact_mod_cast hDs.le))
  have hE : qigrowA_prefixError M ω m l γ f K P ≤ 1 :=
    hprefix.trans (hunit _ ((mul_le_of_le_one_right hCn.le hdecay).trans (le_add_of_nonneg_left hCs.le)))
  obtain ⟨w, hwEq, hwOsc, hwFit⟩ := hw ξ
  have hactive := hAct Ds (k j) m r₀ (by omega) (by omega) P O
    (fun h ↦ (lt_irrefl _ (hP _ h))) (fun h ↦ by have := hO _ h; omega)
    (Finset.disjoint_left.mpr fun q hq hq' ↦ by have := hP q hq; have := hO q hq'; omega) hO
    γ M hM hγd' K hK₀ (hx.trans ((min_le_right δs _).trans (min_le_left δa _))) ω f hf
    hη.2 hRσ hE (by simpa only [hI] using hcfull l (by omega) (by omega))
    (by simpa only [hI] using hcfull (l + 2) (by omega) hlm)
    u (by simpa only [hI] using hu) e he hα hcone hdj hX₁ (qidirB_strain d cG) w hwEq hwOsc hwFit
  obtain ⟨ε, hε, hεbound, hfit⟩ := hactive
  exact ⟨ε, hε, hεbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hprefix le_rfl) le_rfl) hCJ.le), hfit⟩

end QuenchedIntermittency.Separation
