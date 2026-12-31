module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.LocalStability.Exact.Readout
public import Algsuperdiff.Section3.Cutoff.Limit
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AnomalousScaling.LocalStability.Est.Diffusivity
import AnomalousScaling.LocalStability.Pairings.Geometry
import AnomalousScaling.LocalStability.Whitney.Packing
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.Defs.Sigma

/-!
# The adjoint terms summed over the Whitney cubes

Step 2 of AZ Lemma `l.loc.pairings` (`sections/12-local-stability.tex:286-290`). With
`Γ°_Q = Γ_Q(φ) + (⨍_{9Q} σ_Q |∇φ⁺|²)^{1/2} + σ_Q^{-1/2} 3^l ‖f_ζ‖_{L^∞(9Q)}`
(`pairingsAdjointSize`, with `‖f_ζ‖_{L^∞(9Q)}` replaced by the bound `pairingsReadoutSup`),
`∑_Q |Q| (Γ°_Q)² ≤ C (σ̄_{L'} |W'|)⁻¹`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The bound `6√d 3^{-L'} |W'|⁻¹` of `|f_ζ|` on `9Q`, zero if `9Q` does not meet `W'`. -/
@[expose] noncomputable def pairingsReadoutSup (z' : Vec d) (L' : ℤ) (Q : TriadicCube d) : ℝ :=
  open scoped Classical in
  if (cube (cubeCenter Q) (Q.scale + 2) ∩ cube z' L').Nonempty then
    6 * Real.sqrt d * (3 : ℝ) ^ (-L') * (volume (cube z' L')).toReal⁻¹ else 0

/-- `Γ°_Q`. -/
@[expose] noncomputable def pairingsAdjointSize (σbar : ℤ → ℝ) (z' : Vec d) (L' : ℤ)
    (Dφ Dφp : Vec d → Vec d) (Q : TriadicCube d) : ℝ :=
  Real.sqrt (σbar (Q.scale + 2)) * vectorNormalizedL2On (dilatedCube 5 Q) Dφ +
    Real.sqrt (σbar (Q.scale + 2)) *
      vectorNormalizedL2On (cube (cubeCenter Q) (Q.scale + 2)) Dφp +
    (Real.sqrt (σbar (Q.scale + 2)))⁻¹ * (3 : ℝ) ^ Q.scale * pairingsReadoutSup z' L' Q

theorem pairingsReadoutSup_nonneg (z' : Vec d) (L' : ℤ) (Q : TriadicCube d) :
    0 ≤ pairingsReadoutSup z' L' Q := by
  unfold pairingsReadoutSup
  split_ifs
  · exact mul_nonneg (by positivity) (inv_nonneg.2 ENNReal.toReal_nonneg)
  · exact le_rfl

theorem abs_readoutDensity_le_pairingsReadoutSup {z' : Vec d} {L' : ℤ} {ζ : Vec d}
    (hζ : vecNormSq ζ = 1) {Q : TriadicCube d} {x : Vec d}
    (hx : x ∈ cube (cubeCenter Q) (Q.scale + 2)) :
    |readoutDensity z' L' ζ x| ≤ pairingsReadoutSup z' L' Q := by
  unfold pairingsReadoutSup
  split_ifs with h
  · exact abs_readoutDensity_le hζ x
  · have hx' : x ∉ cube z' L' := fun h' ↦ h ⟨x, hx, h'⟩
    rw [readoutDensity, Set.indicator_of_notMem hx', abs_zero]

theorem pairingsAdjointSize_nonneg (σbar : ℤ → ℝ) (z' : Vec d) (L' : ℤ)
    (Dφ Dφp : Vec d → Vec d) (Q : TriadicCube d) :
    0 ≤ pairingsAdjointSize σbar z' L' Dφ Dφp Q :=
  add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
      (zpow_nonneg zero_le_three _)) (pairingsReadoutSup_nonneg z' L' Q))

/-- `‖F‖²_{L̲²(V)} = |V|⁻¹ ∫_V |F|²`. -/
theorem pairings_vectorNormalizedL2On_sq (V : Set (Vec d)) (F : Vec d → Vec d) :
    vectorNormalizedL2On V F ^ 2 = (volume V).toReal⁻¹ * ∫ x in V, vecNormSq (F x) := by
  have h : ∀ x, Homogenization.euclideanNorm (F x) ^ 2 = vecNormSq (F x) := fun x ↦
    Real.sq_sqrt (vecNormSq_nonneg _)
  unfold vectorNormalizedL2On Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
  rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ sq_nonneg _))]
  simp only [h]

theorem pairings_integrableOn_vecNormSq {V : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict V)) : IntegrableOn (fun x ↦ vecNormSq (F x)) V := by
  unfold vecNormSq vecDot
  exact integrable_finsetSum _ fun k _ ↦
    (memLp_pi_iff.1 hF k).integrable_mul (memLp_pi_iff.1 hF k)

/-- One Whitney cube: `|Q| σ_Q ‖F‖²_{L̲²(aQ)} ≤ 2 ∫_{aQ} F·b F` for `1 ≤ a`, if the quadratic
form of `b` is at least `σ_Q/2` on `aQ`. -/
private theorem pairings_cube_energy_le {Q : TriadicCube d} {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 ≤ σ)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (dilatedCube a Q))) {e : Vec d → ℝ}
    (he : IntegrableOn e (dilatedCube a Q))
    (hle : ∀ x ∈ dilatedCube a Q, σ * vecNormSq (F x) ≤ 2 * e x) :
    ENNReal.ofReal (cubeVolume Q * (Real.sqrt σ * vectorNormalizedL2On (dilatedCube a Q) F) ^ 2) ≤
      2 * ∫⁻ x in dilatedCube a Q, ENNReal.ofReal (e x) := by
  have hm : MeasurableSet (dilatedCube a Q) := Metric.isOpen_ball.measurableSet
  have he0 : ∀ x ∈ dilatedCube a Q, 0 ≤ e x := fun x hx ↦ by
    have h := (mul_nonneg hσ (vecNormSq_nonneg (F x))).trans (hle x hx)
    linarith only [h]
  have hI : σ * (∫ x in dilatedCube a Q, vecNormSq (F x)) ≤
      2 * ∫ x in dilatedCube a Q, e x := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on ((pairings_integrableOn_vecNormSq hF).const_mul _) (he.const_mul _)
      hm hle
  have hvol : cubeVolume Q * (volume (dilatedCube a Q)).toReal⁻¹ ≤ 1 := by
    have h1 : openCubeSet Q ⊆ dilatedCube a Q := dilatedCube_one Q ▸ dilatedCube_mono Q ha
    have h2 : cubeVolume Q ≤ (volume (dilatedCube a Q)).toReal := by
      have h3 : (volume (openCubeSet Q)).toReal = cubeVolume Q := by
        have h4 : openCubeSet Q = rotCube 1 (cubeCenter Q) Q.scale := by
          have h5 := dilatedCube_zpow_eq_cube Q 0
          rw [zpow_zero, dilatedCube_one, add_zero] at h5
          rw [h5, compare_rotCube_one]
        rw [h4, volume_toReal_rotCube (one_mem _)]
        rfl
      rw [← h3]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono h1)
    have h4 : 0 < (volume (dilatedCube a Q)).toReal := (cubeVolume_pos Q).trans_le h2
    rw [← div_eq_mul_inv, div_le_one h4]
    exact h2
  have h0 : 0 ≤ ∫ x in dilatedCube a Q, vecNormSq (F x) :=
    integral_nonneg fun _ ↦ vecNormSq_nonneg _
  have hmain : cubeVolume Q * (Real.sqrt σ * vectorNormalizedL2On (dilatedCube a Q) F) ^ 2 ≤
      2 * ∫ x in dilatedCube a Q, e x := by
    rw [mul_pow, Real.sq_sqrt hσ, pairings_vectorNormalizedL2On_sq]
    have heq : cubeVolume Q * (σ * ((volume (dilatedCube a Q)).toReal⁻¹ *
          ∫ x in dilatedCube a Q, vecNormSq (F x))) =
        (cubeVolume Q * (volume (dilatedCube a Q)).toReal⁻¹) *
          (σ * ∫ x in dilatedCube a Q, vecNormSq (F x)) := by ring
    rw [heq]
    exact (mul_le_of_le_one_left (mul_nonneg hσ h0) hvol).trans hI
  refine (ENNReal.ofReal_le_ofReal hmain).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal he (ae_restrict_of_forall_mem hm he0)]

/-- The comparisons of `σ_Q = σ̄_{l+2}` with `σ̄_{L'}` for `l + 2 ≤ L' + 1` (`12:288`, `12:296`). -/
theorem exists_pairings_sigma_comparisons (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ k L' : ℤ, k ≤ L' + 1 →
        sigmaBar M k ≤ 3 * sigmaBar M L' ∧ (L' ≤ k → sigmaBar M L' ≤ 2 * sigmaBar M k) := by
  obtain ⟨Cs, γs, -, hγs, hsig⟩ := Root.sigmaBar_root_bounds d hc
  refine ⟨min γs (1 / 8), lt_min hγs (by norm_num), fun γ M hM hγ k L' hk ↦ ?_⟩
  have h := fun a b (hab : a ≤ b) ↦
    hsig M hM.2.1 (hM.1 ▸ hγ.trans (min_le_left _ _)) a b hab
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hpos : ∀ j, 0 < sigmaBar M j := fun j ↦ (Annealed.sigmaBar M j).2
  refine ⟨?_, fun hLk ↦ (h L' k hLk).2.1⟩
  rcases le_or_gt k L' with hkL | hkL
  · have h1 : sigmaBar M k ≤ 2 * sigmaBar M L' := (h k L' hkL).2.1
    linarith only [h1, hpos L']
  have hk1 : k = L' + 1 := by omega
  have h1 : 2 * sigmaBar M k ≤
      4 * (3 : ℝ) ^ (M.gamma * ((k : ℝ) - L')) * sigmaBar M L' := (h L' k hkL.le).2.2.1
  have h2 : (3 : ℝ) ^ (M.gamma * ((k : ℝ) - L')) ≤ 3 / 2 := by
    have h3 : M.gamma * ((k : ℝ) - L') ≤ 1 / 4 := by
      rw [hk1, hM.1]
      push_cast
      have := hγ.trans (min_le_right _ _)
      linarith only [this]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans ?_
    refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg zero_le_three _) (by norm_num)
      four_ne_zero).1 ?_
    rw [← Real.rpow_mul_natCast zero_le_three]
    norm_num
  have h3 := mul_le_mul_of_nonneg_right h2 (hpos L').le
  linarith only [h1, h3]

/-- **Step 2** (`12:286-290`): `∑_Q |Q| (Γ°_Q)² ≤ C (σ̄_{L'} |W'|)⁻¹`, for the gradients
`Dφ`, `Dφp` of two functions whose energies in the modified fields sum to at most
`4 (σ̄_{L'} |W'|)⁻¹` (Lemma `l.loc.exact`). -/
theorem exists_pairings_adjoint_sum_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (z' : Vec d) (L' L m : ℤ) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (W U : Set (Vec d)), patch (cube z' L') L' ⊆ W → W ⊆ U →
      ∀ Dφ Dφp : Vec d → Vec d, MemLp Dφ 2 (volume.restrict W) →
        MemLp Dφp 2 (volume.restrict U) →
      let aL := patchCoeff M.nu (sigmaBar M) (cube z' L') L' L ω
      let am := patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L m ω
      IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (aL x) (Dφ x))) W →
      IntegrableOn (fun x ↦ vecDot (Dφp x) (matVecMul (am x) (Dφp x))) U →
      (∫ x in W, vecDot (Dφ x) (matVecMul (aL x) (Dφ x))) +
          (∫ x in U, vecDot (Dφp x) (matVecMul (am x) (Dφp x))) ≤
        4 * (sigmaBar M L' * (volume (cube z' L')).toReal)⁻¹ →
      ∑' Q : whitneyCubes (cube z' L') L', ENNReal.ofReal (cubeVolume Q.1 *
          pairingsAdjointSize (sigmaBar M) z' L' Dφ Dφp Q.1 ^ 2) ≤
        ENNReal.ofReal (C * (sigmaBar M L' * (volume (cube z' L')).toReal)⁻¹) := by
  obtain ⟨Co, hover⟩ := pairings_exists_tsum_lintegral_le d
  obtain ⟨Cn, hnear⟩ := whitney_partition_e d
  obtain ⟨Ci, γi, -, hγi, hint⟩ := exists_interpDiffusivity_patch_bounds d hc
  obtain ⟨γc, hγc, hcomp⟩ := exists_pairings_sigma_comparisons d hc
  refine ⟨24 * Co + 3 * Cn * (72 * d) + 1, min γi γc, by positivity, lt_min hγi hγc, ?_⟩
  intro γ M hM hγ z' L' L m ω hω W U hNW hWU Dφ Dφp hDφ hDφp aL am hIφ hIp hen
  set W' := cube z' L' with hW'
  set N := patch W' L' with hN
  have hpos : ∀ j, 0 < sigmaBar M j := fun j ↦ (Annealed.sigmaBar M j).2
  have hcubeT : W' = translateSet z' (openCubeSet (originCube d L')) := by
    ext y
    rw [hW', mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
  have hvolW : (volume W').toReal = ((3 : ℝ) ^ L') ^ d := by
    rw [hW', ← compare_rotCube_one, volume_toReal_rotCube (one_mem _)]
  have hvol0 : 0 < (volume W').toReal := by
    rw [hvolW]
    positivity
  set Y := (sigmaBar M L' * (volume W').toReal)⁻¹ with hY
  have hY0 : 0 ≤ Y := inv_nonneg.2 (mul_nonneg (hpos _).le hvol0.le)
  set eL : Vec d → ℝ := fun x ↦ vecDot (Dφ x) (matVecMul (aL x) (Dφ x)) with heL
  set em : Vec d → ℝ := fun x ↦ vecDot (Dφp x) (matVecMul (am x) (Dφp x)) with hem
  -- the quadratic forms
  have hform : ∀ (v x : Vec d), 0 ≤ vecDot v (matVecMul (aL x) v) := by
    classical
    intro v x
    rw [vecDot_patchCoeff]
    refine mul_nonneg ?_ (vecNormSq_nonneg _)
    split_ifs
    · have h0 : 0 ≤ localScale W' L' x - ⌊localScale W' L' x⌋ := sub_nonneg.2 (Int.floor_le _)
      have h1 : localScale W' L' x - ⌊localScale W' L' x⌋ ≤ 1 := by
        linarith only [Int.lt_floor_add_one (localScale W' L' x)]
      have h2 := hpos ⌊localScale W' L' x⌋
      have h3 := hpos (⌊localScale W' L' x⌋ + 1)
      unfold interpDiffusivity
      nlinarith only [h0, h1, h2, h3]
    · exact M.nu_pos.le
  have heL0 : ∀ x, 0 ≤ eL x := fun x ↦ hform _ x
  have hem0 : ∀ x, 0 ≤ em x := fun x ↦ (hform _ x).trans_eq (vecDot_patchCoeffFine _).symm
  have hlow : ∀ Q ∈ whitneyCubes W' L', ∀ x ∈ cube (cubeCenter Q) (Q.scale + 2), ∀ v : Vec d,
      sigmaBar M (Q.scale + 2) * vecNormSq v ≤ 2 * vecDot v (matVecMul (aL x) v) := by
    classical
    intro Q hQ x hx v
    have hxN := ((locEst_localScale hQ).1 x hx).1
    have h := (((hint γ M hM (hγ.trans (min_le_left _ _)) W' L' Q hQ).1 x hx).2).1
    rw [vecDot_patchCoeff, ite_eq_left ⟨hω, hxN⟩]
    have h1 := mul_le_mul_of_nonneg_right h (vecNormSq_nonneg v)
    linear_combination 2 * h1
  have h9 : ∀ Q : TriadicCube d, dilatedCube 9 Q = cube (cubeCenter Q) (Q.scale + 2) := fun Q ↦ by
    rw [← dilatedCube_zpow_eq_cube Q 2]
    norm_num
  have hsubN : ∀ (a : ℝ), a ≤ 27 → ∀ Q ∈ whitneyCubes W' L', dilatedCube a Q ⊆ N :=
    fun a ha Q hQ ↦ (dilatedCube_mono Q ha).trans (whitney_partition_b hQ).2.2.2.2
  have hres : ∀ {V V' : Set (Vec d)}, V ⊆ V' → ∀ {F : Vec d → Vec d},
      MemLp F 2 (volume.restrict V') → MemLp F 2 (volume.restrict V) := fun h _ hF ↦
    hF.mono_measure (Measure.restrict_mono h le_rfl)
  -- the two energy terms
  have hsum : ∀ (a : ℝ), 1 ≤ a → a ≤ 9 → ∀ (F : Vec d → Vec d) (e : Vec d → ℝ)
      (V : Set (Vec d)), N ⊆ V → MemLp F 2 (volume.restrict V) → IntegrableOn e V →
      (∀ x, 0 ≤ e x) →
      (∀ Q ∈ whitneyCubes W' L', ∀ x ∈ dilatedCube a Q,
        sigmaBar M (Q.scale + 2) * vecNormSq (F x) ≤ 2 * e x) →
      ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 *
          (Real.sqrt (sigmaBar M (Q.1.scale + 2)) *
            vectorNormalizedL2On (dilatedCube a Q.1) F) ^ 2) ≤
        ENNReal.ofReal (2 * Co * ∫ x in V, e x) := by
    intro a ha1 ha9 F e V hNV hF he he0 hle
    have ha27 : a ≤ 27 := ha9.trans (by norm_num)
    have h1 : ∀ Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 *
          (Real.sqrt (sigmaBar M (Q.1.scale + 2)) *
            vectorNormalizedL2On (dilatedCube a Q.1) F) ^ 2) ≤
        2 * ∫⁻ x in dilatedCube a Q.1, ENNReal.ofReal (e x) := fun Q ↦
      pairings_cube_energy_le ha1 (hpos _).le
        (hres ((hsubN a ha27 _ Q.2).trans hNV) hF)
        (he.mono_set ((hsubN a ha27 _ Q.2).trans hNV)) (hle _ Q.2)
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ he0)]
    refine mul_le_mul_right ((hover W' L' a ha27 _ ?_).trans
      (mul_le_mul_right (lintegral_mono_set hNV) _)) _
    exact (he.mono_set hNV).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hA := hsum 5 (by norm_num) (by norm_num) Dφ eL W hNW hDφ hIφ heL0 fun Q hQ x hx ↦
    hlow Q hQ x (h9 Q ▸ dilatedCube_mono Q (by norm_num) hx) _
  have hB := hsum 9 (by norm_num) le_rfl Dφp em U (hNW.trans hWU) hDφp hIp hem0 fun Q hQ x hx ↦
    (hlow Q hQ x (h9 Q ▸ hx) _).trans_eq (by rw [hem]; simp only [am, vecDot_patchCoeffFine, aL])
  simp only [h9] at hB
  -- the readout term lives on the near cubes
  set c : TriadicCube d → ℝ := fun Q ↦ (Real.sqrt (sigmaBar M (Q.scale + 2)))⁻¹ *
    (3 : ℝ) ^ Q.scale * pairingsReadoutSup z' L' Q with hcdef
  have hC : ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 * c Q.1 ^ 2) ≤
      ENNReal.ofReal (Cn * (72 * d * Y)) := by
    set S : Set (whitneyCubes W' L') := {Q | IsNear W' L' Q.1} with hS
    have hSc : S.encard ≤ Cn := by
      have himage : Subtype.val '' S ⊆ {Q ∈ whitneyCubes W' L' | IsNear W' L' Q} := by
        rintro _ ⟨Q, hQ, rfl⟩
        exact ⟨Q.2, hQ⟩
      have h := (Set.encard_le_encard himage).trans (hcubeT ▸ (hnear z' L').2.1)
      rwa [Subtype.val_injective.encard_image] at h
    have hterm : ∀ Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 * c Q.1 ^ 2) ≤
        S.indicator (fun _ ↦ ENNReal.ofReal (72 * d * Y)) Q := by
      intro Q
      by_cases hmeet : (cube (cubeCenter Q.1) (Q.1.scale + 2) ∩ W').Nonempty
      swap
      · have h0 : c Q.1 = 0 := by
          have h : pairingsReadoutSup z' L' Q.1 = 0 := ite_eq_right hmeet
          simp only [hcdef, h, mul_zero]
        simp [h0]
      have hQS : Q ∈ S := by
        obtain ⟨x, hx, hxW⟩ := hmeet
        refine ⟨x, dilatedCube_mono Q.1 (by norm_num : (9 : ℝ) ≤ 81) (h9 Q.1 ▸ hx), x, hxW, ?_⟩
        rw [dist_self]
        exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)) (zpow_pos three_pos _)
      rw [Set.indicator_of_mem hQS]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlo : L' - 2 ≤ Q.1.scale := by
        have h := (hnear z' L').1
        rw [← hcubeT] at h
        exact h Q.1 Q.2 hQS
      have hhi : Q.1.scale ≤ L' - 1 := whitney_scale_le Q.2
      have hσQ := (hcomp γ M hM (hγ.trans (min_le_right _ _)) (Q.1.scale + 2) L'
        (by omega)).2 (by omega)
      have h3 : (3 : ℝ) ^ Q.1.scale * (3 : ℝ) ^ (-L') ≤ 1 := by
        rw [← zpow_add₀ (three_ne_zero' ℝ)]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hQvol : cubeVolume Q.1 ≤ (volume W').toReal := by
        rw [hvolW, cubeVolume_eq_scaleFactor_pow, cubeScaleFactor]
        exact pow_le_pow_left₀ (zpow_nonneg zero_le_three _)
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) _
      have hsup : pairingsReadoutSup z' L' Q.1 =
          6 * Real.sqrt d * (3 : ℝ) ^ (-L') * (volume W').toReal⁻¹ := ite_eq_left hmeet
      set σQ := sigmaBar M (Q.1.scale + 2) with hσQdef
      have hσQ0 : 0 < σQ := hpos _
      have hinv : σQ⁻¹ ≤ 2 * (sigmaBar M L')⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hσQ0 (hpos _), one_mul]
        exact hσQ
      have hsq : c Q.1 ^ 2 = σQ⁻¹ * ((3 : ℝ) ^ Q.1.scale * (3 : ℝ) ^ (-L')) ^ 2 *
          (36 * d * ((volume W').toReal⁻¹) ^ 2) := by
        simp only [hcdef, hsup, ← hσQdef, mul_pow, inv_pow, Real.sq_sqrt hσQ0.le,
          Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
        ring
      have h4 : σQ⁻¹ * ((3 : ℝ) ^ Q.1.scale * (3 : ℝ) ^ (-L')) ^ 2 ≤ 2 * (sigmaBar M L')⁻¹ :=
        (mul_le_of_le_one_right (inv_nonneg.2 hσQ0.le)
          (pow_le_one₀ (by positivity) h3)).trans hinv
      have hV : 0 ≤ 36 * (d : ℝ) * ((volume W').toReal⁻¹) ^ 2 := by positivity
      rw [hsq]
      refine (mul_le_mul hQvol (mul_le_mul_of_nonneg_right h4 hV)
        (mul_nonneg (mul_nonneg (inv_nonneg.2 hσQ0.le) (sq_nonneg _)) hV)
        hvol0.le).trans_eq ?_
      rw [hY, mul_inv]
      field_simp
      ring
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [← tsum_subtype, ENNReal.tsum_set_const,
      ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) Cn), ENNReal.ofReal_natCast]
    refine mul_le_mul_left ?_ _
    exact_mod_cast hSc
  -- the sum
  set a : TriadicCube d → ℝ := fun Q ↦ Real.sqrt (sigmaBar M (Q.scale + 2)) *
    vectorNormalizedL2On (dilatedCube 5 Q) Dφ with hadef
  set b : TriadicCube d → ℝ := fun Q ↦ Real.sqrt (sigmaBar M (Q.scale + 2)) *
    vectorNormalizedL2On (cube (cubeCenter Q) (Q.scale + 2)) Dφp with hbdef
  have hsplit : ∀ Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 *
        pairingsAdjointSize (sigmaBar M) z' L' Dφ Dφp Q.1 ^ 2) ≤
      3 * (ENNReal.ofReal (cubeVolume Q.1 * a Q.1 ^ 2) +
        ENNReal.ofReal (cubeVolume Q.1 * b Q.1 ^ 2) +
        ENNReal.ofReal (cubeVolume Q.1 * c Q.1 ^ 2)) := by
    intro Q
    have hv := (cubeVolume_pos Q.1).le
    rw [← ENNReal.ofReal_add (mul_nonneg hv (sq_nonneg _)) (mul_nonneg hv (sq_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hv (sq_nonneg _))
        (mul_nonneg hv (sq_nonneg _))) (mul_nonneg hv (sq_nonneg _)),
      ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : pairingsAdjointSize (sigmaBar M) z' L' Dφ Dφp Q.1 ^ 2 ≤
        3 * (a Q.1 ^ 2 + b Q.1 ^ 2 + c Q.1 ^ 2) := by
      change (a Q.1 + b Q.1 + c Q.1) ^ 2 ≤ _
      nlinarith only [sq_nonneg (a Q.1 - b Q.1), sq_nonneg (a Q.1 - c Q.1),
        sq_nonneg (b Q.1 - c Q.1)]
    refine (mul_le_mul_of_nonneg_left h hv).trans_eq ?_
    ring
  refine (ENNReal.tsum_le_tsum hsplit).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add]
  refine (mul_le_mul_right (add_le_add (add_le_add hA hB) hC) _).trans ?_
  have hEL : 0 ≤ ∫ x in W, eL x := integral_nonneg heL0
  have hEm : 0 ≤ ∫ x in U, em x := integral_nonneg hem0
  have hCo : (0 : ℝ) ≤ Co := Nat.cast_nonneg _
  have hCn : 0 ≤ (Cn : ℝ) * (72 * d * Y) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hCn, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_left hen hCo
  linear_combination 6 * h + hY0

end AnomalousScaling.LocalStability
