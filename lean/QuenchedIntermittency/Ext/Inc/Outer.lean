module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.matInner
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Block.Factors.Scales
import IntermittentField.Exponents.Conventions.Step.Short
import IntermittentField.Exponents.Oscillation.Main
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Propagation.Step.Step3
import MatrixChaos.Common.Euler.MomentsQ.Increment
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Frozen.inviscidExponent_spec

/-! # The quenched outer-cube Frobenius bound

The cell average on the cube at scale `-1` is bounded simultaneously at every
real order (`sections/06-zero.tex:32–36`). -/

public section

open MeasureTheory Filter Set Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

namespace QuenchedIntermittency.Inc

private theorem qiinc_outer_cells {d : ℕ} {N : ℤ} (hN : 2 ≤ N) :
    cellIndex d (-N) (-1) ⊆ {y ∈ cellIndex d (-N) 0 |
      (cube (latticePt (-N) y) (-N) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty} := by
  intro y hy
  refine ⟨quenched_cellIndex_mono (by norm_num) hy, latticePt (-N) y, ?_, ?_⟩
  · rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  · have h := quenched_cells_subset (by omega : -N ≤ -1) hy
      (show latticePt (-N) y ∈ cube (latticePt (-N) y) (-N) by
        rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
        positivity)
    rw [mem_cube_iff_norm_sub_lt, sub_zero] at h
    rw [mem_ball_zero_iff]
    norm_num at h
    linarith

private theorem qiinc_outer_mean {d : ℕ} [NeZero d] {M : ABKModel d} {e : Vec d}
    {p C : ℝ} (hp : 2 ≤ p) {N : ℤ} (hN : 2 ≤ N)
    (hmeas : ∀ (y : Fin d → ℤ), cube (latticePt (-N) y) (-N) ⊆ cube 0 0 →
      ∀ G : Mat d → ℝ, Continuous G →
        AEMeasurable (fun ω ↦ G (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) M.P.toMeasure)
    (hfixed : ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-N) 0 |
          (cube (latticePt (-N) y) (-N) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
        (3 : ℝ) ^ (-(N * d : ℤ)) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ^ p)
        ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e p N hN) :
    let X (ω : ℤ → ShellField d) := cellAvg (cellIndex d (-N) (-1)) (fun y ↦
      frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ p)
    AEMeasurable X M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤
        (ENNReal.ofReal ((3 : ℝ) ^ d * ((d : ℝ) ^ 2) ^ (p / 2 - 1)) *
          ∑ _ : Fin d × Fin d, ENNReal.ofReal C) * inviscidStructureFn M e p N hN := by
  classical
  intro X
  let S := cellIndex d (-N) (-1)
  let T := {y ∈ cellIndex d (-N) 0 |
    (cube (latticePt (-N) y) (-N) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty}
  have hS : S.Finite := finite_cellIndex d _ _
  have hT : T.Finite := exosc_finite_cells N
  have hST : S ⊆ T := qiinc_outer_cells hN
  let B (y : Fin d → ℤ) (ω : ℤ → ShellField d) := inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω
  let w : ℝ := (3 : ℝ) ^ (-(N * d : ℤ))
  let D : ℝ := (3 : ℝ) ^ d * ((d : ℝ) ^ 2) ^ (p / 2 - 1)
  let Y (j : Fin d × Fin d) (ω : ℤ → ShellField d) :=
    ∑ y ∈ hT.toFinset, w * vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) ^ p
  have hp0 : 0 ≤ p := by linarith
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hY0 (j) (ω) : 0 ≤ Y j ω := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg hw (Real.rpow_nonneg (vecNorm_nonneg _) _)
  have hY (j) : AEMeasurable (Y j) M.P.toMeasure := by
    refine Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_
    have hc : Continuous (fun A : Mat d ↦ vecNorm (matVecMul A (Pi.single j.2 1))) := by
      unfold vecNorm matVecMul
      fun_prop
    exact hmeas y (exosc_cell_subset hN (hT.mem_toFinset.1 hy).2) _
      (continuous_const.mul (hc.rpow_const fun _ ↦ Or.inr hp0))
  constructor
  · have hEq (ω) := quenched_cellAvg_eq hS (fun y ↦ frobNorm (B y ω) ^ p)
    change AEMeasurable (fun ω ↦ cellAvg S (fun y ↦ frobNorm (B y ω) ^ p)) M.P.toMeasure
    simp_rw [hEq]
    refine (Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_).div_const _
    exact hmeas y (exosc_cell_subset hN (hST (hS.mem_toFinset.1 hy)).2) _
      (continuous_frobNorm_rpow hp0)
  have hcard : (S.ncard : ℝ)⁻¹ = (3 : ℝ) ^ d * w := by
    dsimp [S, w]
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega), Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -1 - -N)]
    ring
  have hpoint (ω) : X ω ≤ D * ∑ j : Fin d × Fin d, Y j ω := by
    change cellAvg S (fun y ↦ frobNorm (B y ω) ^ p) ≤ _
    rw [quenched_cellAvg_eq hS (fun y ↦ frobNorm (B y ω) ^ p), div_eq_mul_inv, hcard]
    rw [mul_comm (∑ y ∈ hS.toFinset, _), mul_assoc]
    calc (3 : ℝ) ^ d * (w * ∑ y ∈ hS.toFinset, frobNorm (B y ω) ^ p)
        ≤ (3 : ℝ) ^ d * (w * ∑ y ∈ hT.toFinset,
            ((d : ℝ) ^ 2) ^ (p / 2 - 1) * ∑ j : Fin d × Fin d,
              vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) ^ p) := by
          gcongr
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (fun y hy ↦ hT.mem_toFinset.2 (hST (hS.mem_toFinset.1 hy)))
            (fun _ _ _ ↦ Real.rpow_nonneg (frobNorm_nonneg _) _)).trans ?_
          refine Finset.sum_le_sum fun y _ ↦ (frobNorm_rpow_le_sum hp _).trans ?_
          gcongr with j
          simpa [matVecMul, Pi.single_apply] using
            (compare_abs_le_vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) j.1)
      _ = _ := by
        simp only [D, Y, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := hT.toFinset)]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpoint ω)).trans ?_
  simp_rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hY0 j _]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ fun j _ ↦ (hY j).ennreal_ofReal, mul_assoc, Finset.sum_mul]
  gcongr with j
  simpa only [Y, B, w, finsum_mem_eq_finite_toFinset_sum _ (exosc_finite_cells N)] using
    hfixed (Pi.single j.2 1) (bkrem_vecNorm_single j.2)

private theorem qiinc_rate_le_of_short_growth {S : ℕ → ℝ≥0∞} {a b C : ℝ} (hC : 0 < C)
    (hS : ∀ k, 0 < S k ∧ S k < ⊤)
    (h : ∀ k : ℕ, (S k).toReal ≤ C * (3 : ℝ) ^ (b * k))
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k).toReal / ((k : ℝ) + 2)) atTop (𝓝 a)) :
    a ≤ b := by
  have ht := tendsto_add_mul_div_add_mul_atTop_nhds (Real.logb 3 C) 2 b (d := 1) one_ne_zero
  have ht' : Tendsto (fun k : ℕ ↦ (Real.logb 3 C + b * k) / ((k : ℝ) + 2)) atTop (𝓝 b) := by
    simpa only [one_mul, div_one, add_comm (2 : ℝ)] using ht
  refine le_of_tendsto_of_tendsto hlim ht' (Eventually.of_forall fun k ↦ ?_)
  have hlog := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 3)).monotoneOn
    (show (S k).toReal ∈ Ioi 0 from ENNReal.toReal_pos (hS k).1.ne' (hS k).2.ne)
    (show C * (3 : ℝ) ^ (b * k) ∈ Ioi 0 from mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _))
    (h k)
  rw [Real.logb_mul hC.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 3) (by norm_num)] at hlog
  exact div_le_div_of_nonneg_right hlog (by positivity)

private theorem qiinc_absorb_mean_constant {S : ℕ → ℝ≥0∞} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {F : ℝ≥0∞} (hF : F ≠ ⊤)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k).toReal / ((k : ℝ) + 2)) atTop (𝓝 a)) :
    ∀ᶠ k : ℕ in atTop, F * S k ≤ ENNReal.ofReal ((3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 2))) := by
  have ht : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (((k : ℝ) + 2) * (ε / 4))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      ((tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const
        (by positivity))
  filter_upwards [quenched_le_exp_of_logb ha hε hlim, ht.eventually_ge_atTop F.toReal] with k hk hF'
  have hF'' : F ≤ ENNReal.ofReal ((3 : ℝ) ^ (((k : ℝ) + 2) * (ε / 4))) :=
    (ENNReal.ofReal_toReal hF) ▸ ENNReal.ofReal_le_ofReal hF'
  refine (mul_le_mul' hF'' hk).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_add (by norm_num)]
  congr 2
  ring

/-- On one conull event, the Frobenius cell moments on `□₋₁` grow at most as
`3^(N * (ξ_p + ε))` for all admissible real orders and positive `ε`. -/
theorem qiinc_outer_frob_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃! x : ℝ, IsInviscidExponent M p x,
        (∀ p hp hps, 0 < inviscidExponent M p (hξ p hp hps) ∧
          inviscidExponent M p (hξ p hp hps) < p / 2) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ pstar),
          ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop,
          cellAvg (cellIndex d (-N) (-1)) (fun y ↦
            let B := inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω
            matInner B B ^ (p / 2)) ≤ (3 : ℝ) ^ ((N : ℝ) * (inviscidExponent M p (hξ p hp hps) + ε)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, c₁, C₁, hγ₁, hc₁, -, Hξ⟩ := exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, hγ₂, hc₂, HF⟩ := exosc_fixed d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, HM⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  obtain ⟨γ₄, c₄, C₄, hγ₄, hc₄, -, HS⟩ := exconv_short d hd cstar hcstar κ hκ
  let c := min c₁ (min c₂ c₄)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₄)
  obtain ⟨γ₅, hγ₅, HT⟩ := bkfac_window hκ.1 (c := c / 2) (by positivity)
  refine ⟨min γ₅ (min (min γ₁ γ₂) (min γ₃ γ₄)), c,
    lt_min hγ₅ (lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄)), hc, ?_⟩
  intro γ hγ hle
  simp only [le_min_iff] at hle
  obtain ⟨h₅, ⟨h₁, h₂⟩, h₃, h₄⟩ := hle
  let h := (blockLength κ γ : ℝ)
  let t := (γ * h) ^ (-(1 / 2 : ℝ))
  have hh : 0 ≤ (blockLength κ γ : ℝ) := by
    have hk : 0 ≤ κ := by linarith only [hκ.1]
    exact_mod_cast (show 0 ≤ blockLength κ γ from Int.ceil_nonneg (mul_nonneg hk (abs_nonneg _)))
  have ht : 0 ≤ t := Real.rpow_nonneg (mul_nonneg hγ.le hh) _
  have hcap : 4 ≤ c * t := by
    have := HT γ hγ h₅
    change 2 ≤ (c / 2) * t at this
    linarith
  refine ⟨hcap, fun M hM hrot ↦ ?_⟩
  have hp₁ {p : ℝ} (hp : p ≤ c * t) : p ≤ c₁ * t :=
    hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht)
  have hp₂ {p : ℝ} (hp : p ≤ c * t) : p ≤ c₂ * t :=
    hp.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ht)
  have hp₄ {p : ℝ} (hp : p ≤ c * t) : p ≤ c₄ * t :=
    hp.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) ht)
  obtain ⟨-, Cpγ, H⟩ := Hξ γ hγ h₁
  obtain ⟨a, hlim, hconv, -, hb, -⟩ := H M hM hrot
  obtain ⟨e, he⟩ := exexist_unit_vec d hd
  have ha (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ c * t) : 0 < a p :=
    (by nlinarith : 0 < p * γ / 2).trans_le ((le_max_left _ _).trans (hb p hp (hp₁ hps)).1)
  have hshort (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ c * t) :=
    HS γ hγ h₄ p hp (hp₄ hps)
  have hpos (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ c * t) (v : Vec d) (hv : vecNorm v = 1)
      (N : ℤ) (hN : 2 ≤ N) : 0 < inviscidStructureFn M v p N hN ∧ inviscidStructureFn M v p N hN < ⊤ := by
    obtain ⟨C, -, H⟩ := (hshort p hp hps).2
    obtain ⟨h0, htop, -⟩ := H M hM hrot v hv N hN 0
    exact ⟨h0, htop⟩
  have hax (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ c * t) : IsInviscidExponent M p (a p) :=
    fun v hv ↦ Common.qicommon_tendsto_logRate
      (Eventually.of_forall fun k ↦ hpos p hp hps v hv (k + 2) (by omega))
      (hlim v hv p hp (hp₁ hps)).1
  have hξ (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ c * t) : ∃! x, IsInviscidExponent M p x :=
    ⟨a p, hax p hp hps, fun x hx ↦ EReal.coe_injective (tendsto_nhds_unique
      (hx e he) (hax p hp hps e he))⟩
  have hEq (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ c * t) : inviscidExponent M p (hξ p hp hps) = a p :=
    (hξ p hp hps).unique (inviscidExponent_spec (hξ p hp hps)).1 (hax p hp hps)
  have key := quenched_interp_ae (μ := M.P.toMeasure) (fun N : ℕ ↦ finite_cellIndex d (-(N : ℤ)) (-1))
    (x := fun ω N y ↦ frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω))
    (Eventually.of_forall fun _ _ _ ↦ frobNorm_nonneg _) (a := 2) (b := c * t) (c := 1)
    two_pos (by linarith) one_pos (hconv.subset (fun _ hx ↦ ⟨hx.1, hp₁ hx.2⟩) (convex_Icc _ _))
    (fun p hp ↦ (ha p hp.1 hp.2).le) ?_
  · refine ⟨hξ, ?_, ?_⟩
    · intro p hp hps
      rw [hEq p hp hps]
      refine ⟨ha p hp hps, ?_⟩
      obtain ⟨hbnd, C, hC, HC⟩ := hshort p hp hps
      have hC' := mul_pos hC (ENNReal.toReal_pos (hpos p hp hps e he 2 (by omega)).1.ne'
        (hpos p hp hps e he 2 (by omega)).2.ne)
      refine (qiinc_rate_le_of_short_growth hC' (fun k ↦ hpos p hp hps e he (k + 2) (by omega))
        (fun k ↦ ?_) (hlim e he p hp (hp₁ hps)).1).trans_lt hbnd
      have h := (HC M hM hrot e he 2 (by omega) k).2.2
      rw [mul_right_comm] at h
      simpa only [add_comm (2 : ℤ)] using h
    · filter_upwards [key] with ω hω p hp hps ε hε
      rw [hEq p hp hps]
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hω p ⟨hp, hps⟩ ε hε)
      filter_upwards [eventually_ge_atTop (K : ℤ)] with N hN
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) := ⟨N.toNat, by omega⟩
      have hn := hK n (by omega)
      push_cast
      have hFrob (B : Mat d) : matInner B B ^ (p / 2) = frobNorm B ^ p := by
        rw [pgstep_matInner_self, ← Real.rpow_natCast, ← Real.rpow_mul (frobNorm_nonneg _)]
        rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      simpa only [hFrob, div_one] using hn
  · intro p hp ε hε
    simp only [div_one]
    obtain ⟨C, -, HC⟩ := HF γ hγ h₂ p hp.1 (hp₂ hp.2)
    have H (N : ℕ) (hN : 2 ≤ N) := qiinc_outer_mean hp.1 (by omega : 2 ≤ (N : ℤ))
      (HM γ hγ h₃ M hM hrot (-(N : ℤ))) (fun ξ hξ ↦ HC M hM hrot e ξ he hξ (N : ℤ) (by omega))
    refine quenched_ae_eventually_le M.P.toMeasure ((eventually_ge_atTop 2).mono fun N hN ↦ (H N hN).1)
      (a p) hε ?_
    have hF : ENNReal.ofReal ((3 : ℝ) ^ d * ((d : ℝ) ^ 2) ^ (p / 2 - 1)) *
        (∑ _ : Fin d × Fin d, ENNReal.ofReal C) ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (qiinc_absorb_mean_constant (ha p hp.1 hp.2) hε hF
      (hlim e he p hp.1 (hp₁ hp.2)).1)
    filter_upwards [eventually_ge_atTop (K + 2)] with N hN
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 2 := ⟨N - 2, by omega⟩
    exact (H (k + 2) (by omega)).2.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hK k (by omega))

end QuenchedIntermittency.Inc
