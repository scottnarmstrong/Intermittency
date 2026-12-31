module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.TwoLevel.WindowAB.Faces
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.WindowAB.Top
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-! # Descent in one window, the descent estimate (`04-window.tex:52-60`, Lemma 6.2 (b))

On the event that `ℰ_{1/16}(W; a_l, σ̄_l) ≤ ε` and `∑ ε_r ≤ ε` (`ε ≤ t`), the solution `u = u_W[e]`
of the window `W = z + □_l` satisfies, for `f = u - ℓ_e` and `V_r = x + □_r`,
`M(V_r; f) + |∇ℓ(f, V_r)| ≤ C ε`, `E(u, V_{l'+2}) ≤ C ε` and `M(V_{l'+4}; u) ≤ 1`.
The proof is the paper's: the top of the chain from `exists_two_window_top_defect` (AZ Lemma 5.7(a)
at `t = 1/16`) and volume comparison, the one-step decay `exists_two_window_step` (AZ Lemma 5.7(b),
index `1/4`, so `ℰ_{1/32}`), and the box chain `exists_box_chain_bound` (AZ Lemma 9.4(a), second
assertion, `ϑ = 3^{-1/4}`). `pathError` is `ε_r` of (e.win.eps). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Window

variable {d : ℕ}

private theorem qidesB_cube_subset {z x : Vec d} {l k : ℤ} (hx : x ∈ cube z (l - 2))
    (hk : k ≤ l - 1) : cube x k ⊆ cube z l := by
  intro w hw
  rw [chain_cube_eq_pi] at hx hw ⊢
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have h1 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ l / 3 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk
    rwa [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at h
  have h2 : (3 : ℝ) ^ (l - 2) = (3 : ℝ) ^ l / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  intro i hi
  obtain ⟨hx1, hx2⟩ := hx i (Set.mem_univ i)
  obtain ⟨hw1, hw2⟩ := hw i (Set.mem_univ i)
  rw [h2] at hx1 hx2
  constructor <;> linarith only [hx1, hx2, hw1, hw2, h1, h3]


/-- On a cube: `E ≤ M`, `M ≤ E + |∇ℓ|` and `|∇ℓ| ≤ 14 M` (AZ (9.1) and `e.two.pyth`). -/
private theorem qidesB_fit (x : Vec d) (k : ℤ) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x k))) :
    affineExcessScaled k (cube x k) F ≤ cubeOscillation (cube x k) k F ∧
      cubeOscillation (cube x k) k F ≤ affineExcessScaled k (cube x k) F +
        vecNorm (affineSlope (cube x k) (IsBox.affineDomain (isBox_cube x k)) (hF.toLp F)) ∧
      vecNorm (affineSlope (cube x k) (IsBox.affineDomain (isBox_cube x k)) (hF.toLp F)) ≤
        14 * cubeOscillation (cube x k) k F := by
  obtain ⟨c, hmin⟩ := affineMinimizer_toLp (IsBox.affineDomain (isBox_cube x k)) hF
  obtain ⟨h1, h2⟩ := two_pyth (isBox_cube x k) hF hmin
  set g := affineSlope (cube x k) (IsBox.affineDomain (isBox_cube x k)) (hF.toLp F)
  have hE : 0 ≤ affineExcessScaled k (cube x k) F :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hM : 0 ≤ cubeOscillation (cube x k) k F :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hg : vecNorm g ^ 2 = vecNormSq g := vecNorm_sq_eq_vecNormSq g
  refine ⟨le_of_sq_le_sq (by nlinarith only [h1, hg, sq_nonneg (vecNorm g)]) hM,
    le_of_sq_le_sq (by nlinarith only [h2, hg, mul_nonneg hE (vecNorm_nonneg g), hE])
      (add_nonneg hE (vecNorm_nonneg g)),
    FirstOrder.osa_vecNorm_affineSlope_le x k hF⟩

private theorem qidesB_vecNorm_neg (x : Vec d) : vecNorm (-x) = vecNorm x := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (vecNorm_nonneg _) <;>
    simp [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]

/-- A linear function with a unit gradient has oscillation at most `1 / 2` (it is `12^{-1/2}`). -/
private theorem qidesB_oscillation_vecDot (x : Vec d) (k : ℤ) {e : Vec d} (he : vecNorm e = 1)
    (hℓ : MemLp (fun y ↦ vecDot e y) 2 (volume.restrict (cube x k))) :
    cubeOscillation (cube x k) k (fun y ↦ vecDot e y) ≤ 1 / 2 := by
  have hdist : affineDistOn (cube x k) (fun y ↦ vecDot e y) 0 e = 0 := by
    simp [affineDistOn, affineEval, normalizedL2On, volumeAverage]
  have hex : affineExcessRaw (cube x k) (fun y ↦ vecDot e y) = 0 :=
    le_antisymm ((affineExcessRaw_le_affineDistOn _ _ 0 e).trans_eq hdist)
      (affineExcessRaw_nonneg _ _)
  have h := (two_pyth (isBox_cube x k) hℓ (hdist.trans hex.symm)).2
  rw [affineExcessScaled, hex, mul_zero, zero_pow two_ne_zero, zero_add,
    ← vecNorm_sq_eq_vecNormSq, he] at h
  exact le_of_sq_le_sq (by nlinarith only [h]) (by norm_num)

/-- Subtracting a unit affine datum does not increase the excess of `u`. -/
private theorem qidesB_excess_le (U : Set (Vec d)) (u : Vec d → ℝ) (e : Vec d) :
    affineExcessRaw U u ≤ affineExcessRaw U (fun y ↦ u y - vecDot e y) := by
  refine le_csInf (affineDistSet_nonempty _ _) ?_
  rintro _ ⟨p, rfl⟩
  have h : affineDistOn U (fun y ↦ u y - vecDot e y) p.1 p.2 = affineDistOn U u p.1 (e + p.2) := by
    unfold affineDistOn
    congr 1
    funext y
    simp only [affineEval, vecDot_add_left]
    ring
  exact (affineExcessRaw_le_affineDistOn _ _ p.1 (e + p.2)).trans_eq h.symm

private theorem qidesB_pathError_eq [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    (x : Vec d) {r l : ℤ} (hr : r ≤ l) :
    pathError M.nu (sigmaBar M) ∅ 1 ω x r l = TwoLevel.cubeError M (1 / 4 / 8) x r l ω := by
  have hfun : (fun z ↦ coeffField M.nu l ω z - coeffField M.nu r ω z) = shellBand ω r l := by
    funext z
    rw [coeffField_eq_add_shellBand M.nu ω r l z]
    abel
  simp only [pathError, pathCentre_empty, TwoLevel.cubeError, compare_rotCube_one, hr,
    ite_true, min_eq_left hr]
  norm_num only
  rw [hfun]

/-- **Lemma 6.2 (b)** (`04-window.tex`), the descent in one window, for a fixed realization.
Here `u = u_W[e]` is the solution of `-∇·a_l∇u = 0` in `W = z + □_l` with `u - ℓ_e ∈ H¹₀(W)`,
`V_r = x + □_r`, `ε_r = ℰ_{1/32}(V_r; a_l - (k_l - k_r)_{V_r}, σ̄_r)` (`pathError` with no
marked scale) and `s₀ = l' + 2`. If `ℰ_{1/16}(W; a_l, σ̄_l) ≤ ε`, `ε ≤ t` and
`∑_{s₀ ≤ r ≤ l-1} ε_r ≤ ε`, then for `f = u - ℓ_e` and `s₀ ≤ r ≤ l-1`
`M(V_r; f) + |∇ℓ(f, V_r)| ≤ C ε`, `E(u, V_{s₀}) ≤ C ε`, and `M(V_{s₀+2}; u) ≤ 1` if `C ε ≤ 1/2`
(`s₀ + 3 ≤ l`; in the paper `s₀ + 2 = l' + 4 ≤ l - 1` as `k_in ≥ 6`). The constants `t`, `C`
depend only on `d`; no assumption on `γ`, `p` or `l - s₀` is needed here. -/
theorem qidesB_far (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ t C : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ 0 < C ∧
    ∀ ε : ℝ, ε ≤ t →
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z x : Vec d) (l s₀ : ℤ),
      x ∈ cube z (l - 2) → s₀ + 3 ≤ l →
      homogErrorS (1 / 16) 1 z l (coeffField M.nu l ω) (sigmaBar M l) ≤ ε →
      ∑ r ∈ Finset.Icc s₀ (l - 1), pathError M.nu (sigmaBar M) ∅ 1 ω x r l ≤ ε →
      ∀ e : Vec d, vecNorm e = 1 → ∀ u : H1Function (cube z l),
      IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube z l) u 0 →
      (∃ w : H10Function (cube z l), w.toH1Function.toFun =ᵐ[volume.restrict (cube z l)]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      (∀ r ∈ Finset.Icc s₀ (l - 1), ∀ hf : MemLp f 2 (volume.restrict (cube x r)),
        cubeOscillation (cube x r) r f +
          vecNorm (affineSlope (cube x r) (IsBox.affineDomain (isBox_cube x r)) (hf.toLp f)) ≤
            C * ε) ∧
      affineExcessScaled s₀ (cube x s₀) u.toFun ≤ C * ε ∧
      (C * ε ≤ 1 / 2 → cubeOscillation (cube x (s₀ + 2)) (s₀ + 2) u.toFun ≤ 1) := by
  classical
  obtain ⟨Ct, hCt, Htop⟩ := exists_two_window_top_defect d hd
  set θ : ℝ := (3 : ℝ) ^ (-(1 / 4) : ℝ) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos three_pos _
  have hθ : (3 : ℝ) ^ (-(1 / 2) : ℝ) < θ :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨b, t₁, A, hb, ht₁, hA, HA⟩ := exists_two_window_step d hd (s := 1 / 4) (θ := θ)
    (by norm_num) le_rfl hθ hθ1
  obtain ⟨B, hB, HB⟩ := exists_box_chain_bound d b (by omega) θ hθ0 hθ1
  set Kc : ℝ := (3 : ℝ) ^ (1 + (d : ℝ) / 2) with hKc
  have hKc0 : 0 < Kc := Real.rpow_pos_of_pos three_pos _
  set mb : ℝ := Kc * Ct / 2 with hmb
  set P₀ : ℝ := B * (1 + 15 * mb) * Real.exp (B * A) with hP₀
  set C : ℝ := 2 * B * (2 * Kc * Ct + P₀ * A) + 60 * Kc * Ct with hC
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hP₀0 : 0 < P₀ := by positivity
  have hC0 : 0 < C := by positivity
  have hCge : 60 * Kc * Ct ≤ C := by
    have : 0 ≤ 2 * B * (2 * Kc * Ct + P₀ * A) := by positivity
    linarith only [this]
  refine ⟨min t₁ (1 / 4), C, lt_min ht₁.1 (by norm_num), min_le_right _ _, hC0, ?_⟩
  intro ε hεt M ω z x l s₀ hx hs₀ htop hsum e he u hu hbc f
  have hεt₁ : ε ≤ t₁ := hεt.trans (min_le_left _ _)
  have hε4 : ε ≤ 1 / 4 := hεt.trans (min_le_right _ _)
  have hεk0 : ∀ k, 0 ≤ pathError M.nu (sigmaBar M) ∅ 1 ω x k l :=
    fun k ↦ homogErrorS_nonneg (by norm_num) ..
  have hε0 : 0 ≤ ε := (Finset.sum_nonneg fun k _ ↦ hεk0 k).trans hsum
  have hεkle : ∀ k ∈ Finset.Icc s₀ (l - 1),
      pathError M.nu (sigmaBar M) ∅ 1 ω x k l ≤ ε :=
    fun k hk ↦ (Finset.single_le_sum (fun j _ ↦ hεk0 j) hk).trans hsum
  have hx2 : x ∈ cube z l := chainA_cube_subset z (by omega) hx
  have hsub (k : ℤ) (hk : k ≤ l - 1) : cube x k ⊆ cube z l := qidesB_cube_subset hx hk
  have hℓ (e' : Vec d) : MemLp (fun y ↦ vecDot e' y) 2 (volume.restrict (cube z l)) := by
    have : IsFiniteMeasure (volumeMeasureOn (cube z l)) :=
      (isBox_cube z l).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
    exact (H1Function.affineOnIsSobolevRegularDomain
      (isBox_cube z l).isDomain.isSobolevRegularDomain e').memL2.ae_eq (.of_forall fun y ↦
        H1Function.affineOnIsSobolevRegularDomain_apply _ _ y)
  have hF : MemLp f 2 (volume.restrict (cube z l)) := u.memL2.sub (hℓ e)
  have hFk (k : ℤ) (hk : k ≤ l - 1) : MemLp f 2 (volume.restrict (cube x k)) :=
    hF.mono_measure (Measure.restrict_mono (hsub k hk) le_rfl)
  -- the top of the chain
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hell := coeffField_isUniformlyElliptic M.nu_pos l ω (isBox_cube z l).isBounded
  have hsymm : ∀ᵐ y ∂volume.restrict (cube z l),
      symmPart (coeffField M.nu l ω y) = M.nu • (1 : Mat d) :=
    .of_forall fun y ↦ FirstOrder.osa_symmPart_coeffField M.nu l ω y
  have htopd := Htop z l (coeffField M.nu l ω) hell M.nu M.nu_pos hsymm (sigmaBar M l) hσ e he u
    hu hbc
  dsimp only at htopd
  have hE0 : 0 ≤ homogErrorS (1 / 16) 1 z l (coeffField M.nu l ω) (sigmaBar M l) :=
    homogErrorS_nonneg (by norm_num) ..
  have hχ : (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) f ≤ 2 * Ct * ε := by
    refine htopd.trans ?_
    have h2 : homogErrorS (1 / 16) 1 z l (coeffField M.nu l ω) (sigmaBar M l) *
        (1 + 2 * homogErrorS (1 / 16) 1 z l (coeffField M.nu l ω) (sigmaBar M l)) ≤ 2 * ε := by
      nlinarith only [hE0, htop, hε4]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hCt.le]
  have hMtop : cubeOscillation (cube z l) l f ≤ 2 * Ct * ε := by
    refine le_trans ?_ hχ
    have : IsFiniteMeasure (volume.restrict (cube z l)) :=
      isFiniteMeasure_restrict.2 (isBox_cube z l).isBounded.measure_lt_top.ne
    have hpos : 0 < volume (cube z l) :=
      (ENNReal.toReal_pos_iff.1 (isBox_cube z l).volume_toReal_pos).1
    have h := normalizedL2On_sub_average_le_sub_const hpos
      (isBox_cube z l).isBounded.measure_lt_top.ne (hF.integrable one_le_two) hF.integrable_sq 0
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using h)
      (zpow_nonneg three_pos.le _)
  have hm1 : cubeOscillation (cube x (l - 1)) (l - 1) f ≤ Kc * (2 * Ct * ε) := by
    have h := LocalStability.collar_cubeOscillation_le (hsub (l - 1) le_rfl) hF
    have e1 : (l : ℝ) - ((l - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [e1, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hMtop hKc0.le)
  have hm1b : Kc * (2 * Ct * ε) ≤ mb := by
    rw [hmb]
    nlinarith only [mul_pos hKc0 hCt, hε4]
  -- the claim (a)
  have hmain : ∀ r (hr : r ∈ Finset.Icc s₀ (l - 1)), cubeOscillation (cube x r) r f +
      vecNorm (affineSlope (cube x r) (IsBox.affineDomain (isBox_cube x r))
        ((hFk r (Finset.mem_Icc.1 hr).2).toLp f)) ≤ C * ε := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    obtain ⟨hE₁, hM₁, hg₁⟩ := qidesB_fit x (l - 1) (hFk (l - 1) le_rfl)
    rcases hr2.eq_or_lt with hnear | hlt
    · subst hnear
      have : cubeOscillation (cube x (l - 1)) (l - 1) f + vecNorm (affineSlope (cube x (l - 1))
          (IsBox.affineDomain (isBox_cube x (l - 1))) ((hFk (l - 1) le_rfl).toLp f)) ≤
          15 * (Kc * (2 * Ct * ε)) :=
        calc _ ≤ cubeOscillation (cube x (l - 1)) (l - 1) f +
              14 * cubeOscillation (cube x (l - 1)) (l - 1) f := add_le_add_right hg₁ _
          _ = 15 * cubeOscillation (cube x (l - 1)) (l - 1) f := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hm1 (by norm_num)
      refine this.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hCge hε0, mul_nonneg (mul_nonneg hKc0.le hCt.le) hε0]
    -- the chain from `r` to `l - 1`
    have hbox : ∀ k ∈ Finset.Icc r (l - 1), IsBox ((fun k ↦ cube x k) k) k :=
      fun k _ ↦ isBox_cube x k
    have hnest : MonotoneOn (fun k ↦ cube x k) (Set.Icc r (l - 1)) := fun j _ k _ hjk ↦
      chainA_cube_subset x hjk
    have hbnd := HB r (l - 1) hlt (fun k ↦ cube x k) f hbox hnest (hFk (l - 1) le_rfl)
      (fun k ↦ A * pathError M.nu (sigmaBar M) ∅ 1 ω x k l)
      (fun k _ ↦ mul_nonneg hA.le (hεk0 k))
    dsimp only at hbnd
    have hrec : ∀ k ∈ Finset.Icc (r + b) (l - 1),
        affineExcessScaled (k - b) (cube x (k - b)) f ≤ θ ^ b * affineExcessScaled k (cube x k) f +
          A * pathError M.nu (sigmaBar M) ∅ 1 ω x k l *
            (1 + vecNorm (if hk : k ∈ Finset.Icc r (l - 1) then affineSlope (cube x k)
              (IsBox.affineDomain (isBox_cube x k)) ((hFk k (Finset.mem_Icc.1 hk).2).toLp f)
              else 0)) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
      have hkI : k ∈ Finset.Icc r (l - 1) := Finset.mem_Icc.2 ⟨by omega, hk2⟩
      rw [dite_eq_left hkI]
      obtain ⟨a, ha⟩ := affineMinimizer_toLp (IsBox.affineDomain (isBox_cube x k)) (hFk k hk2)
      have hsm : TwoLevel.cubeError M (1 / 4 / 8) x k l ω ≤ t₁ := by
        rw [← qidesB_pathError_eq M ω x (by omega)]
        exact (hεkle k (Finset.mem_Icc.2 ⟨by omega, hk2⟩)).trans hεt₁
      have h := HA M ω z x l r k hx2 hk1 hk2 e he u hu hbc
      dsimp only at h
      rw [Set.inter_eq_left.2 (hsub k hk2), Set.inter_eq_left.2 (hsub (k - b) (by omega))] at h
      have h' := h hsm a _ ha
      rwa [← qidesB_pathError_eq M ω x (by omega)] at h'
    have hr' : r ∈ Finset.Icc r (l - 1) := Finset.mem_Icc.2 ⟨le_rfl, hlt.le⟩
    have hl' : l - 1 ∈ Finset.Icc r (l - 1) := Finset.mem_Icc.2 ⟨hlt.le, le_rfl⟩
    obtain ⟨-, -, hsE⟩ := hbnd hrec
    simp only [dite_eq_left hr', dite_eq_left hl'] at hsE
    obtain ⟨hEr, hMr, -⟩ := qidesB_fit x r (hFk r hr2)
    set ς := ∑ k ∈ Finset.Icc (r + b) (l - 1), A * pathError M.nu (sigmaBar M) ∅ 1 ω x k l
      with hςdef
    have hς0 : 0 ≤ ς := Finset.sum_nonneg fun k _ ↦ mul_nonneg hA.le (hεk0 k)
    have hςε : ς ≤ A * ε := by
      rw [hςdef, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hεk0 k).trans hsum) hA.le
      intro k hk
      have := Finset.mem_Icc.1 hk
      exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
    set g₁ := affineSlope (cube x (l - 1)) (IsBox.affineDomain (isBox_cube x (l - 1)))
      ((hFk (l - 1) le_rfl).toLp f) with hg₁def
    set gr := affineSlope (cube x r) (IsBox.affineDomain (isBox_cube x r))
      ((hFk r hr2).toLp f) with hgrdef
    set E₁ := affineExcessScaled (l - 1) (cube x (l - 1)) f with hE₁def
    have hE₁0 : 0 ≤ E₁ := mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
    have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc r (l - 1), affineExcessScaled k (cube x k) f :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_nonneg three_pos.le _)
        (affineExcessRaw_nonneg _ _)
    have hErs : affineExcessScaled r (cube x r) f ≤
        ∑ k ∈ Finset.Icc r (l - 1), affineExcessScaled k (cube x k) f :=
      Finset.single_le_sum (f := fun k ↦ affineExcessScaled k (cube x k) f)
        (fun k _ ↦ mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)) hr'
    have hgr : vecNorm gr ≤ vecNorm (gr - g₁) + vecNorm g₁ := by
      simpa only [sub_add_cancel] using AnomalousScaling.TwoLevel.chain_vecNorm_add_le (gr - g₁) g₁
    have hP : B * (1 + vecNorm g₁ + E₁) * Real.exp (B * ς) ≤ P₀ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hB0) (Real.exp_le_exp.2 ?_)
        (Real.exp_nonneg _) (by positivity)
      · linarith only [hg₁, hE₁, hm1, hm1b]
      · exact mul_le_mul_of_nonneg_left (hςε.trans (by nlinarith only [hε4, hA])) hB0
    have hPς : B * (1 + vecNorm g₁ + E₁) * Real.exp (B * ς) * ς ≤ P₀ * (A * ε) :=
      mul_le_mul hP hςε hς0 hP₀0.le
    have hfin : 2 * B * (E₁ + B * (1 + vecNorm g₁ + E₁) * Real.exp (B * ς) * ς) ≤
        2 * B * (Kc * (2 * Ct * ε) + P₀ * (A * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hE₁, hm1, hPς]) (by positivity)
    have hCε : C * ε = 2 * B * (Kc * (2 * Ct * ε) + P₀ * (A * ε)) + 60 * Kc * Ct * ε := by
      rw [hC]
      ring
    nlinarith only [hfin, hCε, hsE, hMr, hErs, hgr, hg₁, hm1, hsum0, hEr,
      mul_nonneg (mul_nonneg hKc0.le hCt.le) hε0]
  refine ⟨fun r hr _ ↦ hmain r hr, ?_, fun hCε ↦ ?_⟩
  · have hs0 : s₀ ∈ Finset.Icc s₀ (l - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    obtain ⟨hE, -, -⟩ := qidesB_fit x s₀ (hFk s₀ (by omega))
    have hmn := hmain s₀ hs0
    calc affineExcessScaled s₀ (cube x s₀) u.toFun ≤ affineExcessScaled s₀ (cube x s₀) f :=
          mul_le_mul_of_nonneg_left (qidesB_excess_le _ _ e) (zpow_nonneg three_pos.le _)
      _ ≤ C * ε := hE.trans (by linarith only [hmn, vecNorm_nonneg (affineSlope (cube x s₀)
            (IsBox.affineDomain (isBox_cube x s₀)) ((hFk s₀ (by omega)).toLp f))])
  · have hr₂ : s₀ + 2 ∈ Finset.Icc s₀ (l - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hmn := hmain (s₀ + 2) hr₂
    have hMf : cubeOscillation (cube x (s₀ + 2)) (s₀ + 2) f ≤ 1 / 2 :=
      le_trans (by linarith only [hmn, vecNorm_nonneg (affineSlope (cube x (s₀ + 2))
        (IsBox.affineDomain (isBox_cube x (s₀ + 2))) ((hFk (s₀ + 2) (by omega)).toLp f))])
        hCε
    have hg : MemLp (fun y ↦ vecDot (-e) y) 2 (volume.restrict (cube x (s₀ + 2))) :=
      (hℓ (-e)).mono_measure (Measure.restrict_mono (hsub (s₀ + 2) (by omega)) le_rfl)
    have h := FirstOrder.osa_cubeOscillation_sub_le x (s₀ + 2) (hFk (s₀ + 2) (by omega)) hg
    have hfun : (fun y ↦ f y - vecDot (-e) y) = u.toFun := by
      funext y
      simp only [f, vecDot_neg_left]
      ring
    rw [hfun] at h
    have := qidesB_oscillation_vecDot x (s₀ + 2) (by rwa [qidesB_vecNorm_neg]) hg
    linarith only [h, hMf, this]

end QuenchedIntermittency.Window
