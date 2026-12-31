module

public import QuenchedIntermittency.Moments.Second.SmallDepth
import QuenchedIntermittency.Moments.Second.BandMoment
import QuenchedIntermittency.Moments.Second.PairGeometry
import QuenchedIntermittency.Moments.Second.PairSum
import QuenchedIntermittency.Moments.Scales.Near.Main
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Prelim.Pullback.Haar
import IntermittentField.Exponents.Second.Step
import IntermittentField.Inviscid.Cells.Structure
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import LagrangianIntermittency.Peclet.Upper.Unit

/-! # The second moment of the spatial average (Theorem 5.6) -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- The spatial average has second moment at most `C^p` times the square of
the structure function. The upper order constant is fixed before the molecular ceiling. -/
theorem qisecond_second_moment_of_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C cflat : ℝ, 1 ≤ C ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γflat : ℝ, 0 < γflat ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      (p < 2 → ∀ (u : Vec d), vecNorm u = 1 →
        ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r 2 b) →
      ∀ (m : ℤ) (hl : n + 2 ≤ m) (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * structureFn M e' p m n hl ^ 2 := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨jd, hj⟩ := pow_unbounded_of_one_lt (2 * (1 + (rhoC d + 4) * Real.sqrt d))
    (by norm_num : (1 : ℝ) < 3)
  have hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 := by linarith
  obtain ⟨W, hW, cw, hcw, HW⟩ := qisecond_band_moment_of_growth d hd hcstar hκ hjd
  obtain ⟨cm, D, hcm, -, hD, HM⟩ := Moments.qiscaleB_monotone_of_growth d hd hcstar hκ
  obtain ⟨kb, hkb, cx, γx, X, A, Hx, hcx, -, hγx, hX, hA, hHx, HX⟩ :=
    qisecond_osc_growth_of_one_le d hd hcstar hκ
  obtain ⟨cs, K, Cₛ, hcs, -, hK, hCₛ, HS⟩ := qisecond_twop_and_small_depth_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨γf, hγf, HF⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  let c := min cw (min cm (min cx (min cs (min (1 / 2) (Real.sqrt (Real.log 3 / (4 * A)))))))
  have hc : 0 < c := lt_min hcw.1 (lt_min hcm (lt_min hcx (lt_min hcs (lt_min (by norm_num)
    (Real.sqrt_pos.2 (by positivity))))))
  have hcW : c ≤ cw := by simp [c]
  have hcM : c ≤ cm := by simp [c]
  have hcX : c ≤ cx := by simp [c]
  have hcS : c ≤ cs := by simp [c]
  have hc₁ : c ≤ 1 / 2 := by simp [c]
  have hcsq : A * c ^ 2 ≤ Real.log 3 / 4 := by
    have H := pow_le_pow_left₀ hc.le (show c ≤ Real.sqrt (Real.log 3 / (4 * A)) by simp [c]) 2
    rw [Real.sq_sqrt (by positivity)] at H
    rw [show Real.log 3 / (4 * A) = (Real.log 3 / 4) / A by ring] at H
    exact (mul_comm A _).le.trans ((le_div_iff₀ hA).mp H)
  let U := (d : ℝ) * Real.exp (2 * K)
  let V := (4 / 3 : ℝ) ^ (2 : ℕ)
  let B := max Cₛ (max (W * D ^ 2 * X) (U * V))
  have hB : 1 ≤ B := hCₛ.trans (le_max_left ..)
  refine ⟨434 * B, c, by linarith, hc, hc₁.trans (by norm_num), fun R hR ↦ ?_⟩
  obtain ⟨γw, hγw, HW⟩ := HW c ⟨hc, hcW⟩ R hR
  obtain ⟨γm, hγm, HM⟩ := HM R hR
  obtain ⟨γs, hγs, HS⟩ := HS R hR
  let H : ℝ := max (Hx * (1 + R)) ((jd + kb + 15 : ℕ) : ℝ)
  obtain ⟨δ, hδ, -, Hδ⟩ := Range.exists_block_length_threshold hκ.1 H zero_lt_one 0 zero_lt_one
  refine ⟨min γw (min γm (min γx (min γs (min γf δ)))),
    lt_min hγw.1 (lt_min hγm.1 (lt_min hγx (lt_min hγs (lt_min hγf.1 hδ)))), ?_⟩
  intro γ hγ hγmax M hM hrot p hp hpmax n hmol hGrowth m hl e ξ he hξ
  simp only [le_min_iff] at hγmax
  obtain ⟨hγw', hγm', hγx', hγs', hγf', hδ'⟩ := hγmax
  let h := (blockLength κ γ).toNat
  have hhZ : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _)))
  have hhR : (h : ℝ) = blockLength κ γ := by exact_mod_cast hhZ
  have hbig := (Hδ γ hγ hδ' h hhZ).1
  have hh : jd + kb + 15 ≤ h := by exact_mod_cast (le_max_right .. |>.trans hbig)
  have hfac (a : ℝ) (ha : c ≤ a) : p ≤ a * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpmax.trans (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by rw [← hhR]; positivity) _))
  have hbound := HS γ hγ hγs' M hM hrot p hp (hfac cs hcS) n hmol m hl e ξ he hξ
  have hp₀ : 0 ≤ p := by linarith
  have hBpow {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ B) :
      ENNReal.ofReal (a ^ p) ≤ ENNReal.ofReal (B ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha hle hp₀)
  let Y := ENNReal.ofReal (B ^ p) * structureFn M e p m n hl ^ 2
  have hfinal : 434 * Y ≤ ENNReal.ofReal ((434 * B) ^ p) * structureFn M e p m n hl ^ 2 := by
    rw [Real.mul_rpow (by norm_num) (by linarith), ENNReal.ofReal_mul (by positivity), mul_assoc]
    apply mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by
      conv_lhs => rw [← Real.rpow_one 434]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  by_cases hsmall : m - n < 4 * (h : ℤ)
  · exact (hbound.2.2 (hhZ ▸ hsmall)).trans
      ((mul_le_mul' (hBpow (by linarith) (le_max_left ..)) le_rfl).trans
        ((le_mul_of_one_le_left' (by norm_num)).trans hfinal))
  have hlarge : 4 * (h : ℤ) ≤ m - n := by omega
  have hh₀ : (0 : ℤ) < h := by omega
  have ⟨horder, horder', _⟩ :=
    PathMoments.ljmpar_order_consequences hc.le hc₁ hγ (by rw [← hhR]; exact_mod_cast (show 1 ≤ h by omega)) hp₀ hpmax
  let q := ((m - n - 2) / h).toNat
  have hq : (q : ℤ) = (m - n - 2) / h :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hh₀.le)
  have hrem := Int.emod_add_mul_ediv (m - n - 2) (h : ℤ)
  have hrem₁ := Int.emod_lt_of_pos (m - n - 2) hh₀
  have hrem₀ := Int.emod_nonneg (m - n - 2) hh₀.ne'
  rw [← hq, mul_comm (h : ℤ) (q : ℤ)] at hrem
  have hq₀ : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    simp [hz] at hrem
    omega
  let l (k : ℕ) : ℤ := m - ((k : ℤ) + 1) * h
  have hscale (k : Fin q) : n + 2 ≤ l k.1 := by
    have := mul_le_mul_of_nonneg_right (show (k.1 : ℤ) + 1 ≤ q by exact_mod_cast k.2) hh₀.le
    dsimp [l]
    omega
  have hdepth (k : ℕ) : l k + (h : ℤ) ≤ m := by
    dsimp [l]
    nlinarith only [mul_nonneg (Int.natCast_nonneg k) hh₀.le]
  let L := cellIndex d n (m - 2)
  let : Fintype L := (finite_cellIndex ..).fintype
  let : Nonempty L := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let f (a : L) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n a.1) n) ω) ξ)
  let F (a : L) (ω : ℤ → ShellField d) := ENNReal.ofReal (f a ω ^ p)
  let P (a b : L) := ∫⁻ ω, F a ω * F b ω ∂M.P.toMeasure
  let dist (a b : L) := ‖latticePt n a.1 - latticePt n b.1‖
  let T (s : ℤ) : ℝ := 3 ^ (s + jd + 7)
  let S (a b : L) := dist a b < (3 : ℝ) ^ (n + ((2 * h : ℕ) : ℤ)) / 2
  let Q (k : Fin q) (a b : L) := T (l k.1) < dist a b ∧ dist a b ≤ T (l k.1 + h)
  let v : ℝ≥0∞ := (Fintype.card L : ℝ≥0∞)⁻¹
  have hcover (a b : L) : S a b ∨ ∃ k, Q k a b := by
    by_cases hab : S a b
    · exact Or.inl hab
    refine Or.inr ?_
    have hlast : l (q - 1) < n + 2 + h := by
      have hq' : ((q - 1 : ℕ) : ℤ) + 1 = q := by omega
      dsimp [l]
      rw [hq']
      omega
    have hpow : T (l (q - 1)) < (3 : ℝ) ^ (n + ((2 * h : ℕ) : ℤ)) / 2 := by
      have hle : T (l (q - 1)) ≤ 3 ^ (n + ((2 * h : ℕ) : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by dsimp [T]; omega)
      rw [show n + ((2 * h : ℕ) : ℤ) = n + ((2 * h : ℕ) : ℤ) - 1 + 1 by omega, zpow_add_one₀ (by norm_num)]
      linarith only [hle, zpow_pos (by norm_num : (0 : ℝ) < 3) (n + ((2 * h : ℕ) : ℤ) - 1)]
    have hex : ∃ k : ℕ, k < q ∧ T (l k) < dist a b := ⟨q - 1, by omega, hpow.trans_le (le_of_not_gt hab)⟩
    refine ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
    by_cases hz : Nat.find hex = 0
    · have hdiam (z : L) : ‖latticePt n z.1‖ < (3 : ℝ) ^ (m - 2) / 2 := by
        simpa only [sub_zero] using mem_cube_iff_norm_sub_lt.mp (ivcells_mem_cellIndex.mp z.2)
      have hd' : dist a b ≤ (3 : ℝ) ^ (m - 2) := by
        change ‖latticePt n a.1 - latticePt n b.1‖ ≤ _
        linarith only [norm_sub_le (latticePt n a.1) (latticePt n b.1), hdiam a, hdiam b]
      exact hd'.trans (zpow_le_zpow_right₀ (by norm_num) (by dsimp [l]; rw [hz]; simp; omega))
    · have hprev : ¬ (Nat.find hex - 1 < q ∧ T (l (Nat.find hex - 1)) < dist a b) :=
        Nat.find_min hex (by omega)
      have hshift : l (Nat.find hex - 1) = l (Nat.find hex) + h := by
        have hcast : ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = Nat.find hex := by omega
        dsimp [l]
        rw [hcast]
        ring
      exact le_of_not_gt fun Hlt ↦ hprev ⟨by have := (Nat.find_spec hex).1; omega, hshift.symm ▸ Hlt⟩
  have hF (a : L) : AEMeasurable (F a) M.P.toMeasure := qisecond_cell_measurable M hl p ξ a
  have hAvg (r : ℝ) (ω : ℤ → ShellField d) :
      ENNReal.ofReal (spatialAvg M r m n hl ξ ω) = v * ∑ a, ENNReal.ofReal (f a ω ^ r) :=
    lipeu_ofReal_cellAvg (fun a ↦ Real.rpow_nonneg (vecNorm_nonneg _) r)
  have hv : v ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hfull : (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) =
      v ^ 2 * ∑ a, ∑ b, P a b := by
    have hprod (ω : ℤ → ShellField d) :
        ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 = v ^ 2 * ∑ a, ∑ b, F a ω * F b ω := by
      rw [hAvg, mul_pow, pow_two (∑ a, ENNReal.ofReal (f a ω ^ p)), Finset.sum_mul]
      simp only [Finset.mul_sum, F]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hv)]
    simpa only [ite_true] using congrArg (v ^ 2 * ·) (qisecond_lintegral_pairs (fun _ _ : L ↦ True) F hF)
  have hband (k : Fin q) :
      v ^ 2 * (∑ a, ∑ b, if Q k a b then P a b else 0) ≤
        (8 * Y) * (27 * ENNReal.ofReal ((1 / 3 : ℝ) ^ k.1)) := by
    let j := l k.1 + jd + 5
    have hJ : j ≤ m - kb - 3 := by have := hdepth k.1; dsimp [j]; omega
    have hwin := HW ⟨hγ, hγw', hp, hpmax⟩ M hM hrot n hmol
      (fun h j ↦ hGrowth h (Pi.single j 1) (extwo_vecNorm_single j)) e he m (l k.1) (hscale k)
      (by have := hdepth k.1; omega) ξ hξ h (by omega)
    have hmono := HM ⟨hγ, hγm', hp, hfac cm hcM⟩ M hM hrot hM.2.2 n hmol hGrowth e he
      (l k.1) m (hscale k) (by have := hdepth k.1; omega)
    have hosc := HX R hR γ hγ hγx' ((le_max_left ..).trans hbig |>.trans_eq hhR)
      M hM hrot ξ hξ n m j (by dsimp [j]; have := hscale k; omega) hJ
      (hmol.trans (div_le_self hR (by rw [← hhR]; exact_mod_cast (show 1 ≤ h by omega))))
      p hp (hfac cx hcX)
    have hk : (m - l k.1).toNat = (k.1 + 1) * h := by
      rw [show m - l k.1 = (((k.1 + 1) * h : ℕ) : ℤ) by push_cast; dsimp [l]; ring, Int.toNat_natCast]
    let N := min (3 ^ (d * ((k.1 + 1) * h))) (3 ^ (d * (2 * h)))
    have hw := qisecond_geometric_weight d h k.1 N hd (by omega) (min_le_left ..) (min_le_right ..)
    have hlen : (m : ℝ) - j + 2 ≤ (k.1 + 1 : ℝ) * h := by
      simp only [j, l, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
      linarith only [show (0 : ℝ) ≤ jd from Nat.cast_nonneg jd]
    have hcoef : A * p ^ 2 * γ * h ≤ Real.log 3 := by
      rw [hhR]
      calc
        _ = A * (γ * p ^ 2 * blockLength κ γ) := by ring
        _ ≤ A * c ^ 2 := mul_le_mul_of_nonneg_left horder hA.le
        _ ≤ _ := hcsq.trans (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
    have hgrowth : Real.exp (A * p ^ 2 * γ * ((m : ℝ) - j + 2)) ≤ (3 : ℝ) ^ (k.1 + 1) := by
      conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ A * p ^ 2 * γ * ((k.1 + 1 : ℝ) * h) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (k.1 + 1 : ℝ) * (A * p ^ 2 * γ * h) := by ring
        _ ≤ _ := by push_cast; gcongr
    have hWDX : ENNReal.ofReal (W ^ p) * ENNReal.ofReal (D ^ p) ^ 2 * ENNReal.ofReal (X ^ p) ≤
        ENNReal.ofReal (B ^ p) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity),
        mul_comm p, Real.rpow_natCast_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact hBpow (by positivity) ((le_max_left ..).trans (le_max_right ..))
    dsimp only at hwin
    rw [hk] at hwin
    refine hwin.trans ?_
    have hosc' := hosc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgrowth (by positivity)))
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ X ^ p)] at hosc'
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hmono 2)) le_rfl) hosc').trans ?_
    simp only [mul_pow]
    calc
      _ = (8 * (ENNReal.ofReal (W ^ p) * ENNReal.ofReal (D ^ p) ^ 2 * ENNReal.ofReal (X ^ p)) *
          structureFn M e p m n hl ^ 2) *
          ((N : ℝ≥0∞) * ((3 ^ (d * ((k.1 + 1) * h)) : ℕ) : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal ((3 : ℝ) ^ (k.1 + 1))) := by rw [show (8 : ℝ≥0∞) = 2 ^ 2 * 2 by norm_num]; dsimp only [N]; ac_rfl
      _ ≤ _ := by simpa only [Y, mul_assoc] using mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hWDX) le_rfl) hw
  have hterminal : v ^ 2 * (∑ a, ∑ b, if S a b then P a b else 0) ≤ 2 * Y := by
    let G (a : L) := ∫⁻ ω, F a ω ^ 2 ∂M.P.toMeasure
    have hpair (a b : L) : P a b ≤ G a + G b := by
      rw [← lintegral_add_left' ((hF a).pow_const 2)]
      apply lintegral_mono fun ω ↦ ?_
      rcases le_total (F a ω) (F b ω) with h | h
      · exact (mul_le_mul' h le_rfl).trans (by rw [pow_two (F b ω)]; exact le_add_self)
      · exact (mul_le_mul' le_rfl h).trans (by rw [pow_two]; exact le_self_add)
    have hdegree := fun a : L ↦ qisecond_lattice_degree (S := L) n (2 * h) a.1
    have hcount := qisecond_pair_weight_le S (fun {a b} h ↦ by
      simpa only [S, dist, norm_sub_rev (latticePt n b.1) (latticePt n a.1)] using h) hdegree G
    have hSum : (∑ a, ∑ b, if S a b then P a b else 0) ≤ 2 * (3 ^ (d * (2 * h)) : ℕ) * ∑ a, G a := by
      refine le_trans (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_) hcount
      split_ifs
      · exact hpair a b
      · exact le_rfl
    have hmean : v * ∑ a, G a = ∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure := by
      have heq (a : L) (ω : ℤ → ShellField d) : F a ω ^ 2 = ENNReal.ofReal (f a ω ^ (2 * p)) := by
        change ENNReal.ofReal (f a ω ^ p) ^ 2 = _
        have hz : 0 ≤ f a ω := vecNorm_nonneg _
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hz _), ← Real.rpow_mul_natCast hz, mul_comm p]
        norm_num
      simp_rw [hAvg, ← heq]
      rw [lintegral_const_mul' _ _ hv, lintegral_finsetSum' _ (fun a _ ↦ (hF a).pow_const 2)]
    let t := (m - n).toNat
    have ht : (t : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
    have hv' : v = ((3 ^ (d * (t - 2)) : ℕ) : ℝ≥0∞)⁻¹ := by
      dsimp only [v]
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow (by omega)]
      congr 4
      omega
    have hclock : (3 / 2 : ℝ) * growthExponent d (2 * p) * γ ≤ (d : ℝ) / 4 := by
      have ha := PathMoments.ljmpar_growthExponent_le d (show 2 ≤ 2 * p by linarith)
      have hb : (3 : ℝ) ≤ blockLength κ γ := by rw [← hhR]; exact_mod_cast (show 3 ≤ h by omega)
      have hz := mul_le_mul_of_nonneg_left hb (show 0 ≤ γ * p ^ 2 by positivity)
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith only [horder, horder', hz, mul_le_mul_of_nonneg_right ha hγ.le, hd']
    have htR : (t : ℝ) = (m : ℝ) - n := by exact_mod_cast ht
    have h2p := hbound.2.1
    have hUp : (∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (U ^ p) * ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * t / 4)) := by
      refine h2p.trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_assoc ((d : ℝ) ^ p), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsqrt := Real.sqrt_le_one.mpr (hγw'.trans (hγw.2.trans (by norm_num)))
      have H' := mul_le_mul_of_nonneg_right hclock (show 0 ≤ ((m : ℝ) - n) * Real.log 3 by rw [← htR]; positivity)
      rw [htR]
      nlinarith only [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2 * K * p by positivity), H']
    have hT := qisecond_terminal_weight d h t (by omega) (by omega)
    have hlo := HF hγ hγf' M hM hrot hl he he hp
    rw [structureFunction_eq_cellAvg_of_pos M hrot hl he he (zero_lt_one.trans_le hp)] at hlo
    have hUV : ENNReal.ofReal (U ^ p) ≤ Y := by
      have hh' : ENNReal.ofReal (V ^ p) * ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ^ 2 = 1 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num),
          mul_comm p, Real.rpow_natCast_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow (by positivity) (by norm_num)]
        norm_num [V]
      calc
        _ = ENNReal.ofReal ((U * V) ^ p) * ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ^ 2 := by
          rw [show (U * V) ^ p = U ^ p * V ^ p from Real.mul_rpow (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity : 0 ≤ U ^ p), mul_assoc, hh', mul_one]
        _ ≤ Y := mul_le_mul' (hBpow (by positivity) ((le_max_right ..).trans (le_max_right ..)))
          (pow_le_pow_left' hlo 2)
    refine (mul_le_mul' le_rfl hSum).trans ?_
    calc
      _ = 2 * ((3 ^ (d * (2 * h)) : ℕ) : ℝ≥0∞) * v * (v * ∑ a, G a) := by
        push_cast
        rw [pow_two]
        ac_rfl
      _ ≤ 2 * ENNReal.ofReal (U ^ p) := by
        rw [hmean]
        refine (mul_le_mul' le_rfl hUp).trans ?_
        rw [hv']
        calc
          _ = (2 * ENNReal.ofReal (U ^ p)) *
              (((3 ^ (d * (2 * h)) : ℕ) : ℝ≥0∞) * ((3 ^ (d * (t - 2)) : ℕ) : ℝ≥0∞)⁻¹ *
                ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * t / 4))) := by ac_rfl
          _ ≤ _ := (mul_le_mul' le_rfl hT).trans_eq (mul_one _)
      _ ≤ _ := mul_le_mul' le_rfl hUV
  rw [hfull]
  refine (mul_le_mul' le_rfl (qisecond_pair_cover Q S hcover P)).trans ?_
  rw [mul_add, Finset.mul_sum (s := (Finset.univ : Finset (Fin q)))]
  refine (add_le_add hterminal (Finset.sum_le_sum fun k _ ↦ hband k)).trans ?_
  rw [← Finset.mul_sum]
  calc
    _ ≤ 2 * Y + (8 * Y) * 54 := add_le_add le_rfl (mul_le_mul' le_rfl (qisecond_geometric_sum q))
    _ = 434 * Y := by ring
    _ ≤ _ := hfinal

/-- The spatial average has second moment at most `C^p` times the square of
the structure function. The upper order constant is fixed before the molecular ceiling. -/
theorem qisecond_second_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C cflat : ℝ, 1 ≤ C ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γflat : ℝ, 0 < γflat ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (m : ℤ) (hl : n + 2 ≤ m) (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * structureFn M e' p m n hl ^ 2 := by
  obtain ⟨C, c, hC, hc, hc', H⟩ := qisecond_second_moment_of_growth d hd cstar hcstar κ hκ
  refine ⟨C, c, hC, hc, hc', fun R hR ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H R hR
  exact ⟨γ₀, hγ₀, fun γ hγ hγmax M hM hrot p hp hpmax n hmol ↦
    H γ hγ hγmax M hM hrot p (one_le_two.trans hp) hpmax n hmol
      (fun h ↦ (not_lt_of_ge hp h).elim)⟩

end QuenchedIntermittency
