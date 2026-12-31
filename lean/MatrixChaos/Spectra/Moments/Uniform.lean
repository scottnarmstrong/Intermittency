module

public import MatrixChaos.Spectra.Moments.Mass
import MatrixChaos.Spectra.Moments.Recursion
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Version.SmoothCont
import MatrixChaos.Energy.Sub.Moment
import MatrixChaos.Energy.Bands.Norms
import MatrixChaos.Kernel.K2

/-! Uniform moments of the finite-time mass of a unit cube below the critical order
(`12-spectra.tex:107`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

section FixedTime

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The moments of the trace density at a point. -/
private theorem lintegral_trace_density_rpow_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (energyDensity σS2 σΩ2 β E t ω x).trace ^ p ∂P ≤
      (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (energyExponent d σS2 β * p * (p - 1) / 2 * t))) := by
  let D (i : Fin d) (ω : Ω) := energyDensity σS2 σΩ2 β E t ω x i i
  have hD (i : Fin d) (ω : Ω) : 0 ≤ D i ω := by
    simp only [D, energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
    exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  have hm (i : Fin d) : ∫⁻ ω, ENNReal.ofReal (D i ω) ^ p ∂P =
      ENNReal.ofReal (Real.exp (energyExponent d σS2 β * p * (p - 1) / 2 * t)) := by
    obtain ⟨hi, he⟩ := Energy.integral_energyDensity_quad_rpow hd hS.le hΩ
      (fun h => hS.ne' (congrArg Prod.fst h)) (hk.satisfiesK1 hd) (Kernel.k2_apply_zero hk) hX hE
      t x (e := Pi.single i 1) (by simp) p
    simp only [mulVec_single_one, single_dotProduct, col_apply, one_mul] at hi he
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun ω => Real.rpow_nonneg (hD i ω) p)]
    exact lintegral_congr fun ω => ENNReal.ofReal_rpow_of_nonneg (hD i ω) hp.le
  calc
    _ ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ p * ∑ i, ENNReal.ofReal (D i ω) ^ p ∂P := by
      refine lintegral_mono fun ω => ?_
      have h := sum_rpow_le_card_rpow_mul Finset.univ (fun i => ENNReal.ofReal (D i ω)) hp
      rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ => hD i ω, Finset.card_univ, Fintype.card_fin] at h
    _ = _ := by
      have hmeas (i : Fin d) : Measurable fun ω => ENNReal.ofReal (D i ω) ^ p := by
        refine Measurable.pow_const (Measurable.ennreal_ofReal ?_) p
        have h : Measurable fun ω => E t ω x := (hE.1 t).comp (measurable_id.prodMk measurable_const)
        simp only [D, energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
        exact (Finset.measurable_fun_sum _ fun j _ =>
          (h.eval.eval).mul (h.eval.eval)).const_mul _
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ fun i _ => hmeas i]
      simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A fixed-time moment bound for the mass of a unit cube, of order at least one. -/
theorem lintegral_traceMass_unitCube_rpow_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (t : ℝ≥0) (a : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, traceMass σS2 σΩ2 β E t ω (closedCube a 1 one_pos) ^ p ∂P ≤
      (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (energyExponent d σS2 β * p * (p - 1) / 2 * t))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Q := closedCube a 1 one_pos
  have hQ : MeasurableSet Q := measurableSet_tiltCube a one_pos
  have hvol : volume Q = 1 := by
    rw [energyLimit_closedCube_volume, one_pow, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (energyDensity σS2 σΩ2 β E t ω x).trace
  have hD : Measurable (Function.uncurry D) := (measurable_trace_energyDensity hE t).ennreal_ofReal
  have hjensen (ω : Ω) : traceMass σS2 σΩ2 β E t ω Q ^ p ≤ ∫⁻ x in Q, D ω x ^ p := by
    have h := eLpNorm'_le_eLpNorm'_of_exponent_le (f := D ω) one_pos hp (volume.restrict Q)
      (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [Energy.bandsLp_le_iff one_pos] at h
    simp only [ENNReal.rpow_one] at h
    rw [traceMass, withDensity_apply _ hQ]
    exact (ENNReal.rpow_le_rpow h hp0.le).trans_eq (by
      simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])
  calc
    _ ≤ ∫⁻ ω, (∫⁻ x in Q, D ω x ^ p) ∂P := lintegral_mono hjensen
    _ = ∫⁻ x in Q, ∫⁻ ω, D ω x ^ p ∂P :=
      lintegral_lintegral_swap (hD.pow_const p).aemeasurable
    _ ≤ ∫⁻ _ in Q, (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (energyExponent d σS2 β * p * (p - 1) / 2 * t))) :=
      lintegral_mono fun x => lintegral_trace_density_rpow_le hd hS hΩ hk hE t x hp0
    _ = _ := by rw [setLIntegral_const, hvol, mul_one]

end FixedTime

/-- The diagonal coefficient of the recursion tends to zero with the depth. -/
private theorem exists_depth_coeff_le {c : ℝ} (hc : c < 0) (A : ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ A * Real.exp (c * j) ≤ 1 / 2 := by
  have h : Tendsto (fun j : ℕ => A * Real.exp (c * j)) atTop (𝓝 (A * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc)).const_mul A
  rw [mul_zero] at h
  obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop 1).and
    (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨j, hj, hj'⟩

/-- Below the critical order `2d/v` the moments of the mass of a unit cube are bounded uniformly
in the time, the cube and the noise. -/
theorem exists_uniform_traceMass_moment (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {p : ℝ} (hp : 0 < p)
    (hpv : p < 2 * d / energyExponent d σS2 β) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) E, IsSmoothContVersion hX β E → ∀ (n : ℕ) a,
        ∫⁻ ω, traceMass σS2 σΩ2 β E n ω (closedCube a 1 one_pos) ^ p ∂P ≤ C := by
  let v := energyExponent d σS2 β
  have hv : 0 < v := by unfold v energyExponent tensorB; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p ≤ k + 1 := ⟨⌈p⌉₊, (Nat.le_ceil p).trans (by linarith)⟩
  induction k generalizing p with
  | zero =>
    have hp1 : p ≤ 1 := by simpa using hk
    refine ⟨1 + (d : ℝ≥0∞) ^ (1 : ℝ) * ((d : ℝ≥0∞) * 1), by finiteness, ?_⟩
    intro φ hφ Ω _ P _ X hX E hE n a
    have h := lintegral_traceMass_unitCube_rpow_le hd hS hΩ hφ hE.1.2.2 n a le_rfl
    simp only [sub_self, mul_zero, zero_div, zero_mul, Real.exp_zero, ENNReal.ofReal_one] at h
    refine le_trans (lintegral_mono fun ω => ?_) ((lintegral_add_left measurable_const _).trans_le
      (add_le_add (by simp : ∫⁻ _ : Ω, 1 ∂P ≤ 1) h))
    rcases le_total (traceMass σS2 σΩ2 β E n ω (closedCube a 1 one_pos)) 1 with hz | hz
    · exact le_add_right (ENNReal.rpow_le_one hz hp.le)
    · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_le hz hp1)
  | succ k ih =>
    rcases le_or_gt p 1 with hp1 | hp1
    · exact ih hp hpv (hp1.trans (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
    have hp' : 0 < p - 1 := sub_pos.2 hp1
    obtain ⟨C₂, hC₂, h₂⟩ := ih hp' (by linarith) (by push_cast at hk; linarith)
    obtain ⟨Cw, hCw, hw⟩ := lintegral_restartWeight_rpow_le (β := β) hd hS hΩ k₀ hp
      (by linarith [Real.sqrt_nonneg (d : ℝ)] : 1 ≤ 2 * Real.sqrt (d : ℝ) + 1)
    let N : ℝ≥0∞ := (2 ^ d : ℕ)
    let F := N ^ p * 2 ^ (p - 1) * (N ^ p * N)
    have hF : F ≠ ⊤ := by finiteness
    let c := energyK v p - d * p + d
    have hc : c < 0 := by
      have h : v * p < 2 * d := by rwa [lt_div_iff₀ hv, mul_comm] at hpv
      have he : c = (p - 1) * (v * p - 2 * d) / 2 := by simp only [c, energyK]; ring
      rw [he]
      have := mul_neg_of_pos_of_neg hp' (sub_neg.2 h)
      linarith
    obtain ⟨j, hj, hjc⟩ := exists_depth_coeff_le hc (F.toReal * Cw)
    let w := ENNReal.ofReal (Cw * Real.exp ((energyK v p - d * p) * j))
    let K : ℝ≥0∞ := (⌊Real.exp (j : ℝ)⌋₊ ^ d : ℕ)
    let C₁ : ℝ≥0∞ := (d : ℝ≥0∞) ^ (1 : ℝ) * ((d : ℝ≥0∞) * 1)
    let R := N ^ p * 2 ^ (p - 1) * (K ^ (p - 1) *
      (K * (K * (2 * w * ((N ^ (1 : ℝ) * (N * C₁)) * (N ^ (p - 1) * (N * C₂)))))))
    have hR : R ≠ ⊤ := by finiteness
    have hcoef : F * (K * w) ≤ 1 / 2 := by
      have hK : K ≤ ENNReal.ofReal (Real.exp (d * j)) := by
        rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
        simp only [K, Nat.cast_pow]
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_nonneg _))
      calc
        _ ≤ ENNReal.ofReal F.toReal * (ENNReal.ofReal (Real.exp (d * j)) * w) := by
          rw [ENNReal.ofReal_toReal hF]
          gcongr
        _ = ENNReal.ofReal (F.toReal * Cw * Real.exp (c * j)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul F.toReal_nonneg]
          congr 1
          rw [mul_left_comm (Real.exp _), ← Real.exp_add, mul_assoc]
          congr 3
          simp only [c]
          ring
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hjc
        _ = _ := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    let C₀ := (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (v * p * (p - 1) / 2 * j)))
    refine ⟨C₀ + 2 * R, by finiteness, ?_⟩
    intro φ hφ Ω _ P _ X hX E hE n
    have hK2 := hφ
    induction n using Nat.strong_induction_on generalizing X E with
    | _ n IH =>
      intro a
      rcases lt_or_ge n j with hn | hn
      · refine (lintegral_traceMass_unitCube_rpow_le hd hS hΩ hφ hE.1.2.2 n a hp1.le).trans
          (le_add_right ?_)
        simp only [C₀]
        gcongr
        exact_mod_cast hn.le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        obtain ⟨ER, hER⟩ := exists_isSmoothContVersion hd hS.le hΩ
          (fun h => hS.ne' (congrArg Prod.fst h)) hφ
          (Separable.isSepNoise_restart hX (j : ℝ≥0) (hφ.satisfiesK1 hd).1) β
        have h := lintegral_traceMass_recursion hd hS hΩ hφ hE j m hER.1.2.2 hp1
          (fun c => hw φ hφ P X hX E hE j c) (IH m (by omega) _ _ ER hER)
          (fun b => (lintegral_traceMass_unitCube_rpow_le hd hS hΩ hφ hER.1.2.2 m b le_rfl).trans_eq
            (by simp only [sub_self, mul_zero, zero_div, zero_mul, Real.exp_zero,
                  ENNReal.ofReal_one]; rfl : _ = C₁))
          (h₂ φ hφ P _ _ ER hER m) a
        rw [Nat.cast_add]
        refine h.trans ?_
        calc
          _ = F * (K * w) * (C₀ + 2 * R) + R := by simp only [F, R, N, K, w, v]; ring
          _ ≤ 1 / 2 * (C₀ + 2 * R) + R := by gcongr
          _ ≤ _ := by
            have h2 : (1 / 2 : ℝ≥0∞) * (2 * R) = R := by
              rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul]
            rw [mul_add, h2, add_assoc, ← two_mul, one_div]
            gcongr
            exact (mul_le_mul_left (ENNReal.inv_le_one.2 one_le_two) _).trans_eq (one_mul _)

end MatrixChaos.Spectra
