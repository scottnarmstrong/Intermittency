module

public import IntermittentField.Second.Frac.Energy
public import IntermittentField.Inviscid.Balance.Flux.Pairing

/-!
# `HasSobolevNormLE` bounds of the components give the intrinsic `H^s(D)` norm

For `0 < s < 1` there is `K = K(d, s)` with `‖ψ‖_{W^{s,2}(D)} ≤ K (∑_i C_i²)^{1/2}` whenever the
components `ψ_i` have SS's Bessel bound `HasSobolevNormLE s ψ_i C_i` on `ℝ^d`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity
  SpontaneousStochasticity.Fractional
open scoped ENNReal

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

/-- A field with `H^s` components has a measurable representative. -/
theorem sofrac_measurable_rep {s : ℝ} {ψ : Vec d → Vec d} {C : Fin d → ℝ}
    (h : ∀ i, HasSobolevNormLE s (fun x => ψ x i) (C i)) :
    ∃ ψ' : Vec d → Vec d, (∀ i, Measurable fun x => ψ' x i) ∧ ψ =ᵐ[volume] ψ' := by
  have hm i := (ivflux_memLp (h i)).aestronglyMeasurable
  refine ⟨fun x i => (hm i).mk _ x, fun i => (hm i).stronglyMeasurable_mk.measurable, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => (hm i).ae_eq_mk] with x hx
  exact funext hx

/-- The energy and `L²` parts for measurable components. -/
private theorem sofrac_parts_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (ψ : Vec d → Vec d) (C : Fin d → ℝ), (∀ i, Measurable fun x => ψ x i) →
      (∀ i, HasSobolevNormLE s (fun x => ψ x i) (C i)) →
      fracSeminorm s (cube (0 : Vec d) 0) ψ ^ 2 ≤ K * ENNReal.ofReal (∑ i, C i ^ 2) ∧
      ∫⁻ x in cube (0 : Vec d) 0, ENNReal.ofReal (vecNormSq (ψ x)) ≤ K * ENNReal.ofReal (∑ i, C i ^ 2) := by
  obtain ⟨K, -, hKt, hfwd, -⟩ := exists_hasSobolevNormLE_fractional_comparison d hs0 hs1
  refine ⟨K, hKt, fun ψ C hm h => ?_⟩
  have hC i := ivflux_bound_nonneg (h i)
  have hsum : ∑ i, K * ENNReal.ofReal (C i) ^ 2 = K * ENNReal.ofReal (∑ i, C i ^ 2) := by
    rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    simp only [ENNReal.ofReal_pow (hC _)]
  have hN i := hfwd (fun x => ψ x i) (C i) (h i)
  constructor
  · rw [sofrac_seminorm_sq_eq s ψ hm, ← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (fractionalEnergy_openCube_le s (fun x => ψ x i) 0 1).trans ?_
    exact le_trans (le_add_of_nonneg_left bot_le) (hN i)
  · have hsq : ∀ f : Vec d → ℝ, AEStronglyMeasurable f volume →
        ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := fun f hf => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_mul_natCast]
      simp only [ENNReal.toReal_ofNat]
      norm_num
      exact hf
    have hpt : ∀ x, ENNReal.ofReal (vecNormSq (ψ x)) = ∑ i, ‖ψ x i‖ₑ ^ 2 := fun x => by
      rw [vecNormSq, vecDot, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_self_nonneg _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, sq]
    calc ∫⁻ x in cube (0 : Vec d) 0, ENNReal.ofReal (vecNormSq (ψ x))
        = ∑ i, ∫⁻ x in cube (0 : Vec d) 0, ‖ψ x i‖ₑ ^ 2 := by
          simp_rw [hpt]
          exact lintegral_finsetSum _ fun i _ => (hm i).enorm.pow_const 2
      _ ≤ ∑ i, ∫⁻ x, ‖ψ x i‖ₑ ^ 2 := Finset.sum_le_sum fun i _ => setLIntegral_le_lintegral _ _
      _ = ∑ i, eLpNorm (fun x => ψ x i) 2 volume ^ 2 :=
          Finset.sum_congr rfl fun i _ => hsq _ (hm i).aestronglyMeasurable
      _ ≤ ∑ i, K * ENNReal.ofReal (C i) ^ 2 := Finset.sum_le_sum fun i _ => by
          refine le_trans ?_ (hN i)
          rw [← eLpNorm_comp_measurePreserving (hm i).aestronglyMeasurable
            (PiLp.volume_preserving_ofLp (Fin d))]
          exact le_self_add
      _ = _ := hsum

/-- **Components with `H^s` bounds give the intrinsic `W^{s,2}(D)` norm** (`0 < s < 1`): with
`K = K(d, s)`, `‖ψ‖_{W^{s,2}(D)} ≤ K (∑_i C_i²)^{1/2}` and its Gagliardo seminorm is finite, whenever
`HasSobolevNormLE s ψ_i C_i` for every coordinate `i`. -/
theorem sofrac_fullNorm_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ψ : Vec d → Vec d) (C : Fin d → ℝ),
      (∀ i, HasSobolevNormLE s (fun x => ψ x i) (C i)) →
      fracSeminorm s (cube (0 : Vec d) 0) ψ ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) ψ ≤ K * Real.sqrt (∑ i, C i ^ 2) := by
  obtain ⟨K0, hK0t, H⟩ := sofrac_parts_le (d := d) hs0 hs1
  refine ⟨2 * Real.sqrt K0.toReal + 1, by positivity, fun ψ C h => ?_⟩
  obtain ⟨ψ', hm, hae⟩ := sofrac_measurable_rep h
  have h' i : HasSobolevNormLE s (fun x => ψ' x i) (C i) :=
    ivflux_hasSobolevNormLE_congr (h i) (by filter_upwards [hae] with x hx; rw [hx])
  obtain ⟨H1, H2⟩ := H ψ' C hm h'
  have hrestr : ψ =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ψ' := ae_restrict_of_ae hae
  set T := ∑ i, C i ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hfin : K0 * ENNReal.ofReal T ≠ ⊤ := ENNReal.mul_ne_top hK0t.ne ENNReal.ofReal_ne_top
  have hKT : (K0 * ENNReal.ofReal T).toReal = K0.toReal * T := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT0]
  have hseminorm : fracSeminorm s (cube (0 : Vec d) 0) ψ ≠ ⊤ := by
    rw [sofrac_seminorm_congr hrestr]
    intro htop
    rw [htop] at H1
    exact hfin (top_le_iff.1 (by simpa using H1))
  refine ⟨hseminorm, ?_⟩
  have e1 : (fracSeminorm s (cube (0 : Vec d) 0) ψ).toReal ≤ Real.sqrt (K0.toReal * T) := by
    rw [sofrac_seminorm_congr hrestr] at hseminorm ⊢
    refine Real.le_sqrt_of_sq_le ?_
    rw [← ENNReal.toReal_pow, ← hKT]
    exact ENNReal.toReal_mono hfin H1
  have e2 : Real.sqrt (volumeAverage (cube (0 : Vec d) 0) fun y => vecNormSq (ψ y)) ≤
      Real.sqrt (K0.toReal * T) := by
    refine Real.sqrt_le_sqrt ?_
    have hv : volumeAverage (cube (0 : Vec d) 0) (fun y => vecNormSq (ψ y)) =
        ∫ x in cube (0 : Vec d) 0, vecNormSq (ψ' x) := by
      rw [volumeAverage, sofrac_volume_cube]
      simp only [ENNReal.toReal_one, inv_one, one_mul]
      exact integral_congr_ae (by filter_upwards [hrestr] with x hx; rw [hx])
    have hqe : ∀ v : Vec d, vecNormSq v = ∑ i, v i * v i := fun v => by rw [vecNormSq, vecDot]
    have hnn : 0 ≤ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x => vecNormSq (ψ' x) :=
      Filter.Eventually.of_forall fun x => by
        simp only [Pi.zero_apply, hqe]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hmeas : AEStronglyMeasurable (fun x => vecNormSq (ψ' x)) (volume.restrict (cube (0 : Vec d) 0)) := by
      simp only [hqe]
      exact (Finset.measurable_sum _ fun i _ => (hm i).mul (hm i)).aestronglyMeasurable
    rw [hv, integral_eq_lintegral_of_nonneg_ae hnn hmeas, ← hKT]
    exact ENNReal.toReal_mono hfin H2
  unfold fracFullNorm
  simp only [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  calc _ ≤ Real.sqrt (K0.toReal * T) + Real.sqrt (K0.toReal * T) := add_le_add e2 e1
    _ = 2 * Real.sqrt K0.toReal * Real.sqrt T := by
        rw [Real.sqrt_mul ENNReal.toReal_nonneg]; ring
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg T, Real.sqrt_nonneg K0.toReal]

/-- Components with `H^s` bounds (`s ≥ 0`) form an `L²(D)` field. -/
theorem sofrac_memVectorL2 {s : ℝ} {ψ : Vec d → Vec d} {C : Fin d → ℝ}
    (h : ∀ i, HasSobolevNormLE s (fun x => ψ x i) (C i)) : MemVectorL2 (cube (0 : Vec d) 0) ψ :=
  memLp_pi_iff.2 fun i => (ivflux_memLp (h i)).restrict _

end IntermittentField
