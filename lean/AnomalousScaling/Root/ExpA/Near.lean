module

public import AnomalousScaling.Root.ExpA.Dilution
public import AnomalousScaling.Root.Near.Family
public import AnomalousScaling.Root.ExpA.Shift
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Root.ExpA.Polynomial
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import AnomalousScaling.Prelim.Perturb.SubcubeBudget

/-! # The near subcube sum is controlled by the planar family (07:291) -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem expA_mem_planar {V : Window d} {u : Vec d} {k : ℤ}
    (hk : k ≤ V.scale - 2)
    (hu : ∃ z : Fin d → ℤ, u = (3 : ℝ) ^ k • fun a ↦ (z a : ℝ))
    (hne : V.IsNear (rotCube (V.rot : Mat d) u k)) : u ∈ V.family .pl k := by
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨m, hm⟩ := Int.le.dest hk
  let N : ℤ := 3 ^ m
  have hN0 : 0 < N := pow_pos (by decide) _
  have hNodd : N % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  let w : Fin d → ℤ := fun a ↦ (z a + N / 2) / N
  have hscale : (3 : ℝ) ^ (V.scale - 2) = (3 : ℝ) ^ k * (N : ℝ) := by
    rw [← hm, zpow_add₀ three_ne_zero, zpow_natCast]
    simp [N]
  have hsub : cube ((3 : ℝ) ^ k • fun a ↦ (z a : ℝ)) k ⊆
      cube ((3 : ℝ) ^ (V.scale - 2) • fun a ↦ (w a : ℝ)) (V.scale - 2) := by
    intro y hy
    refine rootNear_mem_cube_iff.2 fun a ↦ ?_
    have hmod := Int.mul_ediv_add_emod (z a + N / 2) N
    have hl := Int.emod_nonneg (z a + N / 2) hN0.ne'
    have hh := Int.emod_lt_of_pos (z a + N / 2) hN0
    have hw : 2 * |z a - N * w a| ≤ N - 1 := by
      have h : |z a - N * w a| ≤ N / 2 := by
        dsimp only [w]
        rw [abs_le]
        constructor <;> omega
      omega
    have hr : 2 * |(z a : ℝ) - (N : ℝ) * (w a : ℝ)| ≤ (N : ℝ) - 1 := by exact_mod_cast hw
    have h3 : 0 < (3 : ℝ) ^ k := zpow_pos three_pos _
    have hb := mul_le_mul_of_nonneg_left hr h3.le
    have hy' := rootNear_mem_cube_iff.1 hy a
    simp only [Pi.smul_apply, smul_eq_mul] at hy' ⊢
    rw [hscale]
    have ht := abs_sub_le (y a) ((3 : ℝ) ^ k * z a) ((3 : ℝ) ^ k * N * w a)
    rw [show (3 : ℝ) ^ k * z a - (3 : ℝ) ^ k * N * w a =
        (3 : ℝ) ^ k * ((z a : ℝ) - N * w a) by ring, abs_mul, abs_of_pos h3] at ht
    linarith only [hb, hy', ht]
  refine ⟨hk, ⟨z, rfl⟩, w, hsub, ?_⟩
  obtain ⟨y, hyQ, hyV⟩ := hne
  exact ⟨y, Set.image_mono hsub hyQ, hyV⟩

private theorem expA_subcube_mem_planar {V : Window d} {x : Vec d} {i k : ℤ}
    (hx : ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ))
    (hk : k ≤ V.scale - 2) {Q : Set (Vec d)}
    (hQ : Q ∈ triadicSubcubes (V.rot : Mat d) x i k) (hn : V.IsNear Q) :
    Q ∈ V.cubeFamily .pl k := by
  obtain ⟨z, -, rfl⟩ := hQ
  refine ⟨_, expA_mem_planar hk ?_ hn, rfl⟩
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨m, hm⟩ := Int.le.dest hk
  refine ⟨fun a ↦ (3 : ℤ) ^ m * y a + z a, ?_⟩
  rw [← hm, zpow_add₀ three_ne_zero, zpow_natCast]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  ring

/-- The comparison in 07:291, with the factor from omitting the geometric normalization. -/
theorem nearError_le_planarError [NeZero d] (V : Window d) (x : Vec d) (i : ℤ)
    (hx : ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ))
    {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) (hs : s₀ ≤ s)
    {U : Set (Vec d)} {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    (hU : ∀ k, ∀ Q ∈ V.cubeFamily .pl k, Q ⊆ U) {σ : ℝ} (hσ : 0 < σ) :
    nearError V x i s a σ ≤
      (ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s₀))))⁻¹ ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (V.error .pl s₀ a σ) := by
  let b := ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s₀)))
  have hb : b ≠ 0 :=
    (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (by linarith only [hs₀])))).ne'
  have hbtop : b ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [(V.ofReal_error .pl hs₀ hs₀' ha hU hσ).2]
  change _ ≤ b⁻¹ ^ (1 / 2 : ℝ) * (b * _) ^ (1 / 2 : ℝ)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← mul_assoc, ENNReal.inv_mul_cancel hb hbtop, one_mul]
  unfold nearError
  refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦ ?_) (by norm_num)
  have he : ((V.scale - (Flavor.pl.top V.scale - n) : ℤ) : ℝ) = n + 2 := by
    simp only [Flavor.top, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring
  rw [he]
  refine mul_le_mul' ?_ (iSup₂_le fun Q hQ ↦ iSup_le fun hn ↦ ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ (3 : ℝ) ^ (-2 * s * (n + 2)) :=
        mul_le_of_le_one_left (Real.rpow_nonneg zero_le_three _)
          (sub_le_self _ (Real.rpow_nonneg zero_le_three _))
      _ ≤ (3 : ℝ) ^ (-(2 * s₀) * (n + 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hs, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · obtain ⟨y, hy, rfl⟩ := expA_subcube_mem_planar hx (by omega) hQ hn
    exact le_iSup₂_of_le y hy le_rfl

/-- The pointwise cubic comparison in 07:295–307. The scalar ϑ bounds the comparator defect
and the variable X combines the outside shift and perturbation size. -/
theorem root_error_cubic_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ∞ ∧ ∀ (M : ABKModel d) (V : Window d) (cV : ℤ)
      (x : Vec d) (i L : ℤ), V.scale ≤ i →
      (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ)) →
      ∀ (s rs ϑ : ℝ), s₀ ≤ s → s ≤ 1 / 4 → 0 ≤ rs →
      |(Annealed.sigmaBar M (min i L) : ℝ) / Annealed.sigmaBar M V.scale - 1| ≤ ϑ → ϑ ≤ 1 / 4 →
      ∀ ω : ℤ → ShellField d,
        let a := fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu (V.rot : Mat d) x i L ω
        let σ : ℝ := Annealed.sigmaBar M (min i L)
        let F := farError V x i s a σ
        let E := canonicalError M.nu M.gamma (fun k ↦ Annealed.sigmaBar M k) V cV .plus s₀ rs ω
        let B := ENNReal.ofReal ((Annealed.sigmaBar M V.scale : ℝ)⁻¹ *
          (3 : ℝ) ^ (M.gamma * (V.scale : ℝ))) *
            V.radius M.gamma (fun z ↦ coeffField M.nu L ω z - coeffField M.nu cV ω z)
        let X := rootShiftSize M V x i L ω + B
        let w := ENNReal.ofReal ((3 : ℝ) ^ (-s * ((i : ℝ) - V.scale)))
        ENNReal.ofReal (homogErrorS s (V.rot : Mat d) x i a σ) ≤
          C * (F + w * ((1 + X) ^ 3 * X + X + ENNReal.ofReal ϑ) +
            (w * (3 * (1 + X) ^ 3)) * (E + E ^ 2 + E ^ 3)) := by
  obtain ⟨Cd, hCd, hdil⟩ := root_error_dilution d hd
  obtain ⟨Cn, hCn, hnear⟩ := root_near_error d hd hs₀ hs₀'
  let k := (ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s₀))))⁻¹ ^ (1 / 2 : ℝ)
  have hk : k ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.2 ?_)
    exact (ENNReal.ofReal_pos.2 (sub_pos.2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs₀])))).ne'
  let C := (Cd : ℝ≥0∞) * max 1 (k * ENNReal.ofReal Cn)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hCd) (le_max_left _ _)
  have hCtop : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (max_lt (by simp) (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top))).ne
  refine ⟨C, hC, hCtop, fun M V cV x i L hi hx s rs ϑ hs hs' hrs hdef hϑ ω ↦ ?_⟩
  intro a σ F E B X w
  have hσ := Provider.Orlicz.sigmaBar_pos M (min i L)
  have hσc := Provider.Orlicz.sigmaBar_pos M V.scale
  have hθ : 0 ≤ (Annealed.sigmaBar M V.scale : ℝ)⁻¹ * matrixOperatorNorm
      (rootCutoffShift M.nu (V.rot : Mat d) x i L ω - volumeAverageMat V.bigCube
        (fun z ↦ coeffField M.nu L ω z - coeffField M.nu V.scale ω z)) :=
    mul_nonneg (inv_nonneg.2 hσc.le) (matrixOperatorNorm_nonneg _)
  have hϑ0 : 0 ≤ ϑ := (abs_nonneg _).trans hdef
  have ha {U : Set (Vec d)} (hU : Bornology.IsBounded U) : IsUniformlyElliptic U a :=
    rootAdjusted_elliptic_on M.nu_pos _ x i L ω hU
  have hscope : ∀ l, ∀ Q ∈ V.cubeFamily .pl l, Q ⊆ V.nbhd (rhoC d + 3) := by
    rintro l _ ⟨y, hy, rfl⟩
    exact subset_closure.trans (V.closure_rotCube_family_subset hy)
  have h2 := nearError_le_planarError V x i hx hs₀ hs₀' hs
    (ha (rootNear_isBounded_nbhd V _)) hscope hσ
  have h3 := (hnear M.nu M.gamma M.nu_pos (fun l ↦ Annealed.sigmaBar M l) V hσc cV
    .pl (by decide) s₀ (Or.inr rfl) L ω (rootCutoffShift M.nu (V.rot : Mat d) x i L ω)
    (rootCutoffShift_isSkew M.nu (V.rot : Mat d) x i L ω) σ ϑ hσ hdef hϑ).2.2.2
  have hE : canonicalError M.nu M.gamma (fun l ↦ Annealed.sigmaBar M l)
      V cV .pl s₀ 0 ω ≤ E :=
    (canonicalError_mono_radius _ _ _ _ _ _ _ hrs ω).trans (canonicalError_pl_le_plus _ _ _ _ _ _ _ _)
  have hθX : rootShiftSize M V x i L ω ≤ X := le_add_of_nonneg_right bot_le
  have hBX : B ≤ X := le_add_of_nonneg_left bot_le
  simp only [ENNReal.ofReal_mul (zero_le_one.trans hCn), ENNReal.ofReal_add zero_le_one hθ,
    ENNReal.ofReal_add hθ hϑ0, ENNReal.ofReal_one] at h3
  have hnear' : ENNReal.ofReal (V.error .pl s₀ a σ) ≤ ENNReal.ofReal Cn *
      ((1 + X) * (1 + X + E) ^ 2 * (X + E) + X + ENNReal.ofReal ϑ) := by
    refine h3.trans ?_
    have hf : 1 + B + canonicalError M.nu M.gamma (fun l ↦ Annealed.sigmaBar M l) V cV .pl s₀ 0 ω
        ≤ 1 + X + E := add_le_add (add_le_add le_rfl hBX) hE
    have hg : B + canonicalError M.nu M.gamma (fun l ↦ Annealed.sigmaBar M l) V cV .pl s₀ 0 ω ≤
        X + E := add_le_add hBX hE
    calc
      _ ≤ ENNReal.ofReal Cn * (1 + X) * (1 + X + E) ^ 2 * (X + E) +
          ENNReal.ofReal Cn * (X + ENNReal.ofReal ϑ) :=
        add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul_right (add_le_add le_rfl hθX) _)
          (pow_le_pow_left' hf 2)) hg) (mul_le_mul_right (add_le_add hθX le_rfl) _)
      _ = _ := by ring
  have hd := (hdil V x i hi s (hs₀.trans_le hs) hs' a
    (fun R hR y j ↦ ha (rotCube_isDomain hR y j).2.1) σ hσ).2
  rw [← ENNReal.ofReal_ofNat (n := 3), ENNReal.ofReal_rpow_of_pos three_pos] at hd
  refine hd.trans ?_
  have hC' : (Cd : ℝ≥0∞) ≤ C := le_mul_of_one_le_right' (le_max_left _ _)
  have hC'' : (Cd : ℝ≥0∞) * (k * ENNReal.ofReal Cn) ≤ C :=
    mul_le_mul_right (le_max_right _ _) _
  let P := (1 + X) ^ 3 * X + X + ENNReal.ofReal ϑ
  let R := 3 * (1 + X) ^ 3 * (E + E ^ 2 + E ^ 3)
  have hpoly : (1 + X) * (1 + X + E) ^ 2 * (X + E) + X + ENNReal.ofReal ϑ ≤ P + R := by
    refine ((add_le_add (add_le_add (rootCubic_bound X E) le_rfl) le_rfl)).trans_eq ?_
    dsimp only [P, R]
    ring
  calc
    _ ≤ (Cd : ℝ≥0∞) * (F + w * (k * (ENNReal.ofReal Cn * (P + R)))) :=
      mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
        (h2.trans (mul_le_mul_right (hnear'.trans (mul_le_mul_right hpoly _)) _)) _)) _
    _ = (Cd : ℝ≥0∞) * F + ((Cd : ℝ≥0∞) * (k * ENNReal.ofReal Cn)) * (w * (P + R)) := by ring
    _ ≤ C * F + C * (w * (P + R)) := add_le_add (mul_le_mul_left hC' _) (mul_le_mul_left hC'' _)
    _ = _ := by dsimp only [P, R]; ring

end AnomalousScaling.Root
