module

public import AnomalousScaling.TwoLevel.WindowAB.Faces
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStability
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Deterministic majorants along one affine window

The pointwise estimates in AZ (09:277–281). On the good event the box chain
gives the slope bound and the weighted excess sum. The complementary estimate
uses the norm on the whole domain.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (vecNorm_eq_sqrt_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem windowAB_fit_bounds {U : Set (Vec d)} {l : ℤ} (hU : IsBox U l)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {c : ℝ} {g : Vec d}
    (hmin : IsAffineMinimizer U f c g) :
    affineExcessScaled l U f ≤ cubeOscillation U l f ∧
      vecNorm g ≤ 14 * cubeOscillation U l f ∧
      cubeOscillation U l f ≤ affineExcessScaled l U f + vecNorm g := by
  obtain ⟨hbelow, habove⟩ := two_pyth hU hf hmin
  let E := affineExcessScaled l U f
  let M := cubeOscillation U l f
  have hE : 0 ≤ E := mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hM : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  rw [← vecNorm_sq_eq_vecNormSq] at hbelow habove
  refine ⟨le_of_sq_le_sq (by nlinarith only [hbelow, sq_nonneg (vecNorm g)]) hM, ?_, ?_⟩
  · exact le_of_sq_le_sq (by nlinarith only [hbelow, sq_nonneg E, sq_nonneg M]) (by positivity)
  · refine le_of_sq_le_sq ?_ (add_nonneg hE (vecNorm_nonneg g))
    nlinarith only [habove, sq_nonneg (vecNorm g), mul_nonneg hE (vecNorm_nonneg g)]

private theorem windowAB_volume_factor {z : Vec d} {m l : ℤ} (hl : l ≤ m)
    {U : Set (Vec d)} (hU : IsBox U l) :
    (3 : ℝ) ^ (m - l) * Real.sqrt ((volume (cube z m)).toReal / (volume U).toReal) ≤
      Real.sqrt (4 ^ d) * Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - l)) := by
  have h3 : 0 < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hvol : ((3 : ℝ) ^ l / 4) ^ d ≤ (volume U).toReal := by
    obtain ⟨lo, hi, rfl, hlen⟩ := hU
    have hlen₀ k := (div_nonneg h3.le (by norm_num : (0 : ℝ) ≤ 4)).trans (hlen k).1
    rw [Real.volume_pi_Ioo_toReal fun k ↦ sub_nonneg.mp (hlen₀ k)]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ by positivity) (fun k _ ↦ (hlen k).1)
  have hratio : (volume (cube z m)).toReal / (volume U).toReal ≤
      (4 * (3 : ℝ) ^ (m - l)) ^ d := by
    rw [div_le_iff₀ hU.volume_toReal_pos, chain_volume_cube]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hvol (by positivity))
    rw [← mul_pow, zpow_sub₀ three_ne_zero]
    field_simp
    exact le_rfl
  have hgap : (0 : ℝ) ≤ (m : ℝ) - l := sub_nonneg.2 (by exact_mod_cast hl)
  let r := (m : ℝ) - l
  have hpow : (3 : ℝ) ^ (m - l) = Real.exp (Real.log 3 * r) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos three_pos, Int.cast_sub, mul_comm]
  have hsqrt : Real.sqrt ((Real.exp (Real.log 3 * r)) ^ d) =
      Real.exp ((d : ℝ) * (Real.log 3 * r) / 2) := by
    rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, ← Real.exp_mul, div_eq_mul_inv, one_mul, div_eq_mul_inv]
  calc
    _ ≤ (3 : ℝ) ^ (m - l) * Real.sqrt ((4 * (3 : ℝ) ^ (m - l)) ^ d) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (zpow_nonneg three_pos.le _)
    _ = Real.sqrt (4 ^ d) * Real.exp ((1 + (d : ℝ) / 2) * Real.log 3 * r) := by
      rw [mul_pow, Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _), 
        hpow, hsqrt, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.sqrt_nonneg _)
      have hlog : Real.log 3 ≤ 2 := by
        simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
          (Real.log_lt_sub_one_of_pos three_pos (by norm_num)).le
      refine mul_le_mul_of_nonneg_right ?_ hgap
      nlinarith only [hlog, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (sub_nonneg.2 hlog)]

private theorem windowAB_from_top {z : Vec d} {m l : ℤ} (hl : l ≤ m) {U : Set (Vec d)}
    (hU : IsBox U l) (hsub : U ⊆ cube z m) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z m))) :
    cubeOscillation U l f ≤
      (Real.sqrt (4 ^ d) * Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - l))) *
        ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f) := by
  have hfu := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have hnorm := normalizedL2On_le_of_subset hsub (isBox_cube z m).volume_toReal_pos
    hU.volume_toReal_pos hf.integrable_sq
  have havg := normalizedL2On_sub_average_le_sub_const
    (pos_iff_ne_zero.2 (ENNReal.toReal_ne_zero.1 hU.volume_toReal_pos.ne').1)
    (hU.isBounded.measure_lt_top.ne) (hfu.integrable one_le_two) hfu.integrable_sq 0
  simp only [sub_zero] at havg
  unfold cubeOscillation
  refine (mul_le_mul_of_nonneg_left (havg.trans hnorm) (zpow_nonneg three_pos.le _)).trans ?_
  calc
    _ = ((3 : ℝ) ^ (m - l) * Real.sqrt ((volume (cube z m)).toReal / (volume U).toReal)) *
        ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f) := by
      have h : (3 : ℝ) ^ (m - l) * 3 ^ (-m) = 3 ^ (-l) := by
        rw [← zpow_add₀ three_ne_zero]
        congr 1
        ring
      rw [mul_mul_mul_comm, h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (windowAB_volume_factor hl hU)
      (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _))

/-- The good-event bounds and the off-event majorant of (09:277–281) at one centre.
The deterministic `χ` is the top defect bound from part (a). -/
theorem exists_two_window_chain_majorants (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s θ : ℝ}
    (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hθ : (3 : ℝ) ^ (-(1 / 2) : ℝ) < θ) (hθ1 : θ < 1) :
    ∃ t C : ℝ, t ∈ Set.Ioc 0 1 ∧ 0 < C ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z x : Vec d) (m c' : ℤ) (H : ℝ),
      x ∈ cube z m → c' < m → (m : ℝ) - c' ≤ H →
      ∀ (e : Vec d), vecNorm e = 1 → ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      let U := fun k ↦ cube x k ∩ cube z m
      ∀ χ : ℝ, 0 ≤ χ → (3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f ≤ χ →
      let ε := fun k ↦ cubeError M (s / 8) x k m ω
      let S := ∑ k ∈ Finset.Ioc c' m, ε k
      let tail := if S ≤ t then 0 else C * Real.exp ((2 + (d : ℝ)) * H) * χ
      ∀ (l : ℤ) (_hl : l ∈ Set.Icc c' m) (hU : IsBox (U l) l)
        (hf : MemLp f 2 (volume.restrict (U l))),
        (cubeOscillation (U l) l f + vecNorm (affineSlope (U l) hU.affineDomain (hf.toLp f)) ≤
          C * (χ + (1 + χ) * S) + tail) ∧
        (affineExcessScaled l (U l) f ≤
          C * θ ^ (m - l) * χ +
            C * (1 + χ) * ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * ε k + tail) := by
  obtain ⟨b, t, A, hb, ht, hA, HA⟩ := exists_two_window_step d hd hs hs4 hθ hθ1
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos three_pos _).trans hθ
  obtain ⟨B, hB, HB⟩ := exists_box_chain_bound d b (by omega) θ hθ0 hθ1
  let K := 16 * Real.sqrt (4 ^ d) * Real.exp (2 + (d : ℝ))
  have hK : 0 < K := by dsimp only [K]; positivity
  let P₀ := B * (1 + K) * Real.exp (B * A)
  have hP₀ : 0 < P₀ := by dsimp only [P₀]; positivity
  let W := (2 + 2 * B) * K
  let J := 2 * B * P₀ * A
  let C := K / θ + W + J + B * K / θ
  have hW : 0 < W := by dsimp only [W]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hKθ : K / θ ≤ C := by dsimp only [C]; linarith only [hW, hJ, show 0 ≤ B * K / θ by positivity]
  have hBKθ : B * K / θ ≤ C := by dsimp only [C]; linarith only [hW, hJ, show 0 ≤ K / θ by positivity]
  have hWC : W ≤ C := by dsimp only [C]; linarith only [hJ, show 0 ≤ K / θ by positivity,
    show 0 ≤ B * K / θ by positivity]
  have hJC : J ≤ C := by dsimp only [C]; linarith only [hW, show 0 ≤ K / θ by positivity,
    show 0 ≤ B * K / θ by positivity]
  have hKC : K ≤ C := ((le_div_iff₀ hθ0).2 (mul_le_of_le_one_right hK.le hθ1.le)).trans hKθ
  refine ⟨t, C, ht, hC, ?_⟩
  intro M ω z x m c' H hx hcm hH e he u hu hbc f U χ hχ htop ε S tail l hl hU hf
  have hF : MemLp f 2 (volume.restrict (cube z m)) := by
    have : IsFiniteMeasure (volumeMeasureOn (cube z m)) :=
      (isBox_cube z m).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
    exact u.memL2.sub ((H1Function.affineOnIsSobolevRegularDomain
      (isBox_cube z m).isDomain.isSobolevRegularDomain e).memL2.ae_eq (.of_forall fun x ↦
        H1Function.affineOnIsSobolevRegularDomain_apply _ _ x))
  have hbox (k : ℤ) (hk : k ≤ m) : IsBox (U k) k := by
    simpa only [min_eq_left hk] using isBox_cube_inter hx k
  have hfU (k : ℤ) : MemLp f 2 (volume.restrict (U k)) :=
    hF.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  let g (k : ℤ) (hk : k ≤ m) := affineSlope (U k) (hbox k hk).affineDomain ((hfU k).toLp f)
  let E (k : ℤ) := affineExcessScaled k (U k) f
  have hfit (k : ℤ) (hk : k ≤ m) := windowAB_fit_bounds (hbox k hk) (hfU k)
    (affineMinimizer_toLp (hbox k hk).affineDomain (hfU k)).choose_spec
  have hg (k : ℤ) (hk : k ≤ m) :
      cubeOscillation (U k) k f + vecNorm (g k hk) + E k ≤
        16 * cubeOscillation (U k) k f := by
    obtain ⟨hE, hgrad, -⟩ := hfit k hk
    change E k ≤ _ at hE
    change vecNorm (g k hk) ≤ _ at hgrad
    linarith only [hE, hgrad]
  have hε (k : ℤ) : 0 ≤ ε k := homogErrorS_nonneg (by positivity) ..
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hε k
  have hsum (k : ℤ) : 0 ≤ ∑ j ∈ Finset.Icc k m, θ ^ (j - k) * ε j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (zpow_nonneg hθ0.le _) (hε j)
  have hmE (k : ℤ) : 0 ≤ E k := mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hV (k : ℤ) (hk : k ≤ m) :
      cubeOscillation (U k) k f ≤
        Real.sqrt (4 ^ d) * Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - k)) * χ :=
    (windowAB_from_top hk (hbox k hk) Set.inter_subset_right hF).trans
      (mul_le_mul_of_nonneg_left htop (by positivity))
  have hcl : c' ≤ l := hl.1
  change (_ + vecNorm (g l hl.2) ≤ _) ∧ (E l ≤ _)
  have hM (k : ℤ) : 0 ≤ cubeOscillation (U k) k f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  by_cases hgood : S ≤ t
  · have htail : tail = 0 := ite_eq_left hgood
    rw [htail, add_zero, add_zero]
    have hKtop (k : ℤ) (hk : k ≤ m) (hk' : m - 1 ≤ k) :
        cubeOscillation (U k) k f + vecNorm (g k hk) + E k ≤ K * χ := by
      have hex : Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - k)) ≤ Real.exp (2 + (d : ℝ)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast (show m - k ≤ 1 by omega))
      have hc := (hV k hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hex (Real.sqrt_nonneg _)) hχ)
      have h0 := hg k hk
      dsimp only [K]
      linarith only [h0, hc]
    by_cases hnear : m - 1 ≤ l
    · have hbase := hKtop l hl.2 hnear
      have hθb : θ ≤ θ ^ (m - l) := by
        have h := zpow_le_zpow_right_of_le_one₀ hθ0 hθ1.le (show m - l ≤ 1 by omega)
        simpa only [zpow_one] using h
      have hKmain : K ≤ C * θ ^ (m - l) := by
        calc
          K ≤ C * θ := (div_le_iff₀ hθ0).1 hKθ
          _ ≤ _ := mul_le_mul_of_nonneg_left hθb hC.le
      constructor
      · have h := mul_le_mul_of_nonneg_right hKC hχ
        nlinarith only [hbase, hmE l, h, mul_nonneg hC.le (mul_nonneg (by positivity : 0 ≤ 1 + χ) hS)]
      · have h := mul_le_mul_of_nonneg_right hKmain hχ
        nlinarith only [hbase, hM l, vecNorm_nonneg (g l hl.2), h,
          mul_nonneg (mul_nonneg hC.le (by positivity : 0 ≤ 1 + χ)) (hsum l)]
    · let m₁ := m - 1
      have hlt : l < m₁ := by omega
      have hnest : MonotoneOn U (Set.Icc l m₁) := fun j _ k _ hjk ↦
        Set.inter_subset_inter_left _ (chainA_cube_subset x hjk)
      have hboxes : ∀ k ∈ Finset.Icc l m₁, IsBox (U k) k :=
        fun k hk ↦ hbox k ((Finset.mem_Icc.1 hk).2.trans (by omega))
      let ε' := fun k ↦ A * ε k
      have hε' (k : ℤ) : 0 ≤ ε' k := mul_nonneg hA.le (hε k)
      have hstep (k : ℤ) (hk : k ∈ Finset.Icc (l + b) m₁) :
          E (k - b) ≤ θ ^ b * E k + ε' k * (1 + vecNorm (g k ((Finset.mem_Icc.1 hk).2.trans (by omega)))) := by
        have hkm := (Finset.mem_Icc.1 hk).2
        have hmem : k ∈ Finset.Ioc c' m := Finset.mem_Ioc.2 ⟨by have := (Finset.mem_Icc.1 hk).1; omega, by omega⟩
        have hsmall := (Finset.single_le_sum (f := ε) (fun k _ ↦ hε k) hmem).trans hgood
        obtain ⟨a, ha⟩ := affineMinimizer_toLp (hbox k (by omega)).affineDomain (hfU k)
        exact HA M ω z x m c' k hx (by have := (Finset.mem_Icc.1 hk).1; omega) (by omega)
          e he u hu hbc hsmall a _ ha
      have hbnd := HB l m₁ hlt U f hboxes hnest (hfU m₁) ε' (fun k _ ↦ hε' k)
      let ξ (k : ℤ) := if hk : k ∈ Finset.Icc l m₁ then g k ((Finset.mem_Icc.1 hk).2.trans (by omega)) else 0
      have hξ (k : ℤ) (hk : k ∈ Finset.Icc l m₁) :
          ξ k = g k ((Finset.mem_Icc.1 hk).2.trans (by omega)) := dite_eq_left hk
      have hrec (k : ℤ) (hk : k ∈ Finset.Icc (l + b) m₁) :
          E (k - b) ≤ θ ^ b * E k + ε' k * (1 + vecNorm (ξ k)) := by
        rw [hξ k (Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hk).1; omega, (Finset.mem_Icc.1 hk).2⟩)]
        exact hstep k hk
      have hh := hbnd hrec
      let I := Finset.Icc (l + b) m₁
      let σ := ∑ k ∈ I, ε' k
      let P := B * (1 + vecNorm (g m₁ (by omega)) + E m₁) * Real.exp (B * σ)
      have hmemb : m₁ ∈ Finset.Icc l m₁ := Finset.mem_Icc.2 ⟨hlt.le, le_rfl⟩
      have hlmem : l ∈ Finset.Icc l m₁ := Finset.mem_Icc.2 ⟨le_rfl, hlt.le⟩
      have hEgood : E l ≤ B * (θ ^ (m₁ - l) * E m₁ + P * ∑ k ∈ I, θ ^ (k - l) * ε' k) := by
        simpa only [dite_eq_left hmemb] using hh.2.1
      have hsumgood : (∑ k ∈ Finset.Icc l m₁, E k) +
          vecNorm (g l hl.2 - g m₁ (by omega)) ≤ B * (E m₁ + P * σ) := by
        simpa only [dite_eq_left hlmem, dite_eq_left hmemb] using hh.2.2
      have hsubI : I ⊆ Finset.Ioc c' m := by
        intro k hk
        have := Finset.mem_Icc.1 hk
        exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
      have hσ : σ ≤ A * S := by
        change ∑ k ∈ I, A * ε k ≤ _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun k _ _ ↦ hε k)) hA.le
      have hbase := hKtop m₁ (by omega) (by omega)
      have hEm : E m₁ ≤ K * χ := by linarith only [hbase, hM m₁, vecNorm_nonneg (g m₁ (by omega))]
      have hP : P ≤ P₀ * (1 + χ) := by
        have hσA : B * σ ≤ B * A := by
          have h := mul_le_mul_of_nonneg_left (hσ.trans (mul_le_mul_of_nonneg_left
            (hgood.trans ht.2) hA.le)) (show 0 ≤ B by positivity)
          linarith only [h]
        have hbase' : 1 + vecNorm (g m₁ (by omega)) + E m₁ ≤ (1 + K) * (1 + χ) := by
          nlinarith only [hbase, hM m₁, hχ, hK]
        dsimp only [P, P₀]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hbase' (by positivity))
          (Real.exp_le_exp.mpr hσA) (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
      have hσnn : 0 ≤ σ := Finset.sum_nonneg fun k _ ↦ hε' k
      have hE' := (Finset.single_le_sum (f := E) (fun k _ ↦ hmE k) hlmem)
      have hgm : vecNorm (g m₁ (by omega)) ≤ K * χ := by linarith only [hbase, hM m₁, hmE m₁]
      have htri := slopeMagnitude_add_le (g l hl.2 - g m₁ (by omega)) (g m₁ (by omega))
      simp only [sub_add_cancel, slopeMagnitude, ← vecNorm_eq_sqrt_vecNormSq] at htri
      have hBσ := mul_le_mul_of_nonneg_left
        (mul_le_mul hP hσ hσnn (mul_nonneg hP₀.le (by positivity))) (show 0 ≤ B by positivity)
      constructor
      · have hosc := (hfit l hl.2).2.2
        change cubeOscillation (U l) l f ≤ E l + vecNorm (g l hl.2) at hosc
        have hbound : cubeOscillation (U l) l f + vecNorm (g l hl.2) ≤
            W * χ + J * (1 + χ) * S := by
          dsimp only [W, J]
          nlinarith only [hE', hsumgood, htri, hosc, hgm, hmE l, hBσ,
            mul_le_mul_of_nonneg_left hEm (show 0 ≤ B by positivity)]
        exact hbound.trans ((add_le_add (mul_le_mul_of_nonneg_right hWC hχ)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJC (by positivity)) hS)).trans_eq
            (by ring))
      · have hsubI' : I ⊆ Finset.Icc l m := by
          intro k hk
          have := Finset.mem_Icc.1 hk
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hsum' : ∑ k ∈ I, θ ^ (k - l) * ε' k ≤ A * ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * ε k := by
          have heq : ∑ k ∈ I, θ ^ (k - l) * ε' k = A * ∑ k ∈ I, θ ^ (k - l) * ε k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
          rw [heq]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubI'
            (fun k _ _ ↦ mul_nonneg (zpow_nonneg hθ0.le _) (hε k))) hA.le
        have hpow : θ ^ (m₁ - l) = θ⁻¹ * θ ^ (m - l) := by
          rw [← zpow_neg_one, ← zpow_add₀ hθ0.ne']
          congr 1
          dsimp only [m₁]
          ring
        have hJP : B * P₀ * A ≤ C := by dsimp only [J] at hJC; nlinarith only [hJC, hJ]
        refine hEgood.trans ?_
        rw [mul_add, hpow]
        refine add_le_add ?_ ?_
        · calc
            _ ≤ B * (θ⁻¹ * θ ^ (m - l) * (K * χ)) := by gcongr
            _ = (B * K / θ) * θ ^ (m - l) * χ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBKθ (zpow_nonneg hθ0.le _)) hχ
        · have hs' : 0 ≤ ∑ k ∈ I, θ ^ (k - l) * ε' k :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_nonneg hθ0.le _) (hε' k)
          calc
            _ ≤ B * ((P₀ * (1 + χ)) * (A * ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * ε k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hP hsum' hs' (by positivity)) (by positivity)
            _ = (B * P₀ * A) * (1 + χ) * ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * ε k := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJP (by positivity)) (hsum l)
  · have htail : tail = C * Real.exp ((2 + (d : ℝ)) * H) * χ := ite_eq_right hgood
    have hex : Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - l)) ≤ Real.exp ((2 + (d : ℝ)) * H) := by
      apply Real.exp_le_exp.mpr
      have hlc : (c' : ℝ) ≤ l := by exact_mod_cast hcl
      exact mul_le_mul_of_nonneg_left (by linarith only [hH, hlc]) (by positivity)
    have hMoff := hV l hl.2
    have hoff : cubeOscillation (U l) l f + vecNorm (g l hl.2) + E l ≤ tail := by
      rw [htail]
      have hcoef : 16 * Real.sqrt (4 ^ d : ℝ) ≤ C := by
        have h1 : (2 : ℝ) ≤ Real.exp (2 + (d : ℝ)) := by
          linarith only [Real.add_one_le_exp (2 + (d : ℝ)), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * Real.sqrt (4 ^ d : ℝ) by positivity)
        exact (show 16 * Real.sqrt (4 ^ d : ℝ) ≤ K by
          dsimp only [K]
          linarith only [h2, Real.sqrt_nonneg (4 ^ d : ℝ)]).trans hKC
      refine (hg l hl.2).trans ?_
      calc
        _ ≤ 16 * (Real.sqrt (4 ^ d) * Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - l)) * χ) :=
          mul_le_mul_of_nonneg_left hMoff (by norm_num)
        _ = (16 * Real.sqrt (4 ^ d)) * Real.exp ((2 + (d : ℝ)) * ((m : ℝ) - l)) * χ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hcoef hex (Real.exp_nonneg _)
          hC.le) hχ
    constructor
    · have hbase : 0 ≤ C * (χ + (1 + χ) * S) := by positivity
      linarith only [hoff, hmE l, hbase]
    · have hbase : 0 ≤ C * θ ^ (m - l) * χ + C * (1 + χ) *
          ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * ε k :=
        add_nonneg (mul_nonneg (mul_nonneg hC.le (zpow_nonneg hθ0.le _)) hχ)
          (mul_nonneg (mul_nonneg hC.le (by positivity)) (hsum l))
      linarith only [hoff, hM l, vecNorm_nonneg (g l hl.2), hbase]

end AnomalousScaling.TwoLevel
