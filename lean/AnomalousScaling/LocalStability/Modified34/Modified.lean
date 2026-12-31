module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.LocalStability.Modified34.Sum
import AnomalousScaling.LocalStability.Est.Moments
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.LocalStability.Modified34.Cube
import AnomalousScaling.LocalStability.Modified34.Measurable
import AnomalousScaling.LocalStability.Modified34.Moments
import AnomalousScaling.Root.Defs.Sigma
import Algsuperdiff.Section3.Cutoff.Control

/-!
# Errors of the modified fields

AZ Lemma `l.loc.modified`, `sections/12-local-stability.tex:313-349`. For
`L^♯ ≤ l ≤ L - 1` and `U_l = z' + □_l`, the errors `ẽ_l` and `ẽ⁺_l`
(`locModifiedError` with the final cutoff `L`, resp. `m`) are `𝒢_i ∨ 𝓕_{(L',m]}`-measurable
and `‖ẽ_l‖_{L^4} + ‖ẽ⁺_l‖_{L^4} ≤ C √γ`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- Measurability of the errors, for every `σ`-algebra on the shell sequences which contains the
exceptional set, the far values of the old shells and the shells of scales in `(L', m]`. -/
private theorem modified_measurable_error [NeZero d] [MeasurableSpace (ℤ → ShellField d)]
    (M : ABKModel d) (hmono : ∀ a b : ℤ, a ≤ b → sigmaBar M a ≤ 2 * sigmaBar M b)
    (z' : Vec d) {L' L r m l : ℤ} (hL : L' ≤ L) (hr : L ≤ r) (hrm : r ≤ m) (hl : L' < l)
    (hlr : l ≤ r) (hgood : MeasurableSet {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω})
    (hfar : ∀ k ≤ L', ∀ x : Vec d,
      WithLp.toLp 2 x ∉ nearNeighbourhood (cube z' L') L' →
        ∀ a c, Measurable fun ω : ℤ → ShellField d ↦ ω k x a c)
    (hfresh : ∀ k, L' < k → k ≤ m → ∀ (x : Vec d) (a c : Fin d),
      Measurable fun ω : ℤ → ShellField d ↦ ω k x a c) :
    Measurable (locModifiedError M z' L' L r l) := by
  classical
  have hband : ∀ (y : Vec d) (a c : Fin d),
      Measurable fun ω : ℤ → ShellField d ↦ TwoLevel.shellBand ω l r y a c := by
    intro y a c
    have heq : (fun ω : ℤ → ShellField d ↦ TwoLevel.shellBand ω l r y a c) = fun ω ↦
        if Cutoff.LowerTailGood ω then ∑ k ∈ Finset.Ioc l r, ω k y a c else 0 := by
      funext ω
      split
      · rename_i h
        have hsum : TwoLevel.shellBand ω l r y = ∑ k ∈ Finset.Ioc l r, ω k y := by
          rw [← coeffField_sub_coeffField (ν := 1) h hlr,
            TwoLevel.coeffField_eq_add_shellBand 1 ω l r y, add_sub_cancel_left]
        rw [hsum, Matrix.sum_apply]
      · rename_i h
        rcases TwoLevel.shellBand_eq_sum ω hlr with ⟨hg, -⟩ | h0
        · exact absurd hg h
        · rw [h0 y]
          rfl
    rw [heq]
    refine Measurable.ite hgood (Finset.measurable_sum _ fun k hk ↦ ?_) measurable_const
    rw [Finset.mem_Ioc] at hk
    exact hfresh k (hl.trans hk.1) (hk.2.trans hrm) y a c
  have hmean : ∀ a c : Fin d, Measurable fun ω : ℤ → ShellField d ↦
      volumeAverageMat (cube z' l) (TwoLevel.shellBand ω l r) a c := by
    intro a c
    have h : StronglyMeasurable (Function.uncurry fun (y : Vec d) (ω : ℤ → ShellField d) ↦
        TwoLevel.shellBand ω l r y a c) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω ↦ (TwoLevel.contDiff_shellBand ω l r a c).continuous)
        fun y ↦ (hband y a c).stronglyMeasurable
    exact ((h.integral_prod_left' (μ := volume.restrict (cube z' l))).measurable).const_mul _
  have hfield := modified_measurable_homogErrorS
    (A := fun ω y ↦ patchCoeff M.nu (sigmaBar M) (cube z' L') L' r ω y -
      volumeAverageMat (cube z' l) (TwoLevel.shellBand ω l r))
    (fun a c ↦ ((measurable_patchCoeff_prod M.nu (sigmaBar M) (cube z' L') (L := r) (m := r)
        (hL.trans hr) le_rfl hgood hfar (fun k hk hkr ↦ hfresh k hk (hkr.trans hrm)) a c).1).sub
      ((hmean a c).comp measurable_snd))
    (fun ω U hU ↦ modified_isUniformlyElliptic M hmono _ _ L' l r ω hU)
    z' l (s := 1 / 32) (σ := sigmaBar M l) (by norm_num) (Annealed.sigmaBar M l).2
  unfold locModifiedError
  simp only [patchCoeffFine_eq_patchCoeff hL hr]
  exact hfield

/-- `γ |log γ|² ≤ 16 √γ`. -/
theorem modified_gamma_log_le {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    γ * |Real.log γ| ^ 2 ≤ 16 * Real.sqrt γ := by
  have hlog : |Real.log γ| ≤ 4 * γ⁻¹ ^ (1 / 4 : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos h0.le h1), ← Real.log_inv]
    exact (Real.log_le_rpow_div (inv_nonneg.2 h0.le) (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq
      (by ring)
  have hsq : (γ⁻¹ ^ (1 / 4 : ℝ)) ^ 2 = (Real.sqrt γ)⁻¹ := by
    rw [← Real.rpow_mul_natCast (inv_nonneg.2 h0.le), ← Real.sqrt_inv, Real.sqrt_eq_rpow]
    norm_num
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlog 2) h0.le).trans_eq ?_
  rw [mul_pow, hsq]
  have h : γ * (Real.sqrt γ)⁻¹ = Real.sqrt γ := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  rw [mul_left_comm, h]
  norm_num

/-- **Errors of the modified fields** (`l.loc.modified`, `12:313-319`). `ẽ_l` is
`locModifiedError M z' L' L L l` and `ẽ⁺_l` is `locModifiedError M z' L' L m l`, where
`z' = latticePt n i.1.2`. Both are `𝒢_i ∨ 𝓕_{(L',m]}`-measurable (and measurable for the
product `σ`-algebra), and `‖ẽ_l‖_{L^4} + ‖ẽ⁺_l‖_{L^4} ≤ C √γ`. -/
theorem loc_modified (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (n L' L m : ℤ), n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m →
          ∀ (i : pairIndex d n L' L m) (l : ℤ), farScale d L' ≤ l → l ≤ L - 1 →
            let e := locModifiedError M (latticePt n i.1.2) L' L L l
            let ep := locModifiedError M (latticePt n i.1.2) L' L m l
            Measurable[farSigma M i ⊔ sigmaIoc M L' m] e ∧
              Measurable[farSigma M i ⊔ sigmaIoc M L' m] ep ∧
              Measurable e ∧ Measurable ep ∧
              eLpNorm e 4 M.P.toMeasure + eLpNorm ep 4 M.P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨Cp, γp, hCp, hγp, hpoint⟩ := exists_locModifiedError_le d hc
  obtain ⟨Ce, γe, hCe, hγe, hmom⟩ := exists_eLpNorm_cubeError_le d hc
  obtain ⟨Cn, hCn, hshells⟩ := exists_eLpNorm_locModifiedShells_le d
  obtain ⟨Cr, γr, -, hγr, hroot⟩ := Root.sigmaBar_root_bounds d hc
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  set K : ℝ := Cp * (2 * Ce + Cn + 16) with hK
  have hK0 : 0 ≤ K := mul_nonneg hCp (by positivity)
  refine ⟨K + K, min (min γp γe) (min γr (min 1 (4 * Ce)⁻¹)), add_nonneg hK0 hK0,
    lt_min (lt_min hγp hγe) (lt_min hγr (lt_min one_pos (inv_pos.2 (by positivity)))), ?_⟩
  intro γ M hM hrot hγ n L' L m hs i l hfarl hlL e ep
  have hγp' : γ ≤ γp := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγe' : γ ≤ γe := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγr' : γ ≤ γr := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ1 : γ ≤ 1 :=
    hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγC : γ ≤ (4 * Ce)⁻¹ :=
    hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmom' := hmom γ M hM hrot hγe'
  obtain ⟨rfl, hcs, -⟩ := hM
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hmono : ∀ a b : ℤ, a ≤ b → sigmaBar M a ≤ 2 * sigmaBar M b := fun a b h ↦
    (hroot M hcs hγr' a b h).2.1
  set z' : Vec d := latticePt n i.1.2 with hz'
  have hL'l : L' < l := by
    have h : 0 ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ := Int.ceil_nonneg
      (Real.logb_nonneg (by norm_num)
        (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := d))))
    unfold farScale farOffset at hfarl
    omega
  -- measurability
  have hmeas : ∀ r : ℤ, L ≤ r → r ≤ m → l ≤ r →
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] (locModifiedError M z' L' L r l) ∧
        Measurable (locModifiedError M z' L' L r l) := by
    intro r hr hrm hlr
    constructor
    · set 𝒜 := farSigma M i ⊔ sigmaIoc M L' m with h𝒜
      have hgood : MeasurableSet[𝒜] {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω} := by
        refine (le_sup_left : farSigma M i ≤ 𝒜) _ (MeasurableSet.of_compl
          (le_sup_right (α := MeasurableSpace (ℤ → ShellField d)) _
            (MeasurableSpace.measurableSet_generateFrom ?_)))
        exact ae_iff.1 (Cutoff.ae_lowerTailGood M)
      have hfar : ∀ k ≤ L', ∀ x : Vec d,
          WithLp.toLp 2 x ∉ nearNeighbourhood (cube z' L') L' →
            ∀ a c, Measurable[𝒜] fun ω : ℤ → ShellField d ↦ ω k x a c := by
        intro k hk x hx a c
        have hxS : x ∈ {x : Vec d | ∀ y ∈ cube z' L',
            2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ Book.Ch02.vecNorm (x - y)} := by
          intro y hy
          refine not_lt.1 fun h ↦ hx (Metric.mem_thickening_iff.2 ⟨_, ⟨y, hy, rfl⟩, ?_⟩)
          rwa [dist_eq_norm]
        have h : Measurable[farSigma M i] fun ω : ℤ → ShellField d ↦ ω k x := by
          refine Measurable.of_comap_le (le_trans ?_ le_sup_left)
          exact le_iSup₂_of_le k hk (le_iSup₂_of_le x hxS le_rfl)
        exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp
          (h.mono le_sup_left le_rfl))
      have hfresh : ∀ k, L' < k → k ≤ m → ∀ (x : Vec d) (a c : Fin d),
          Measurable[𝒜] fun ω : ℤ → ShellField d ↦ ω k x a c := by
        intro k hk hkm x a c
        have h : Measurable[sigmaIoc M L' m] fun ω : ℤ → ShellField d ↦ ω k :=
          Measurable.of_comap_le (le_trans
            (le_iSup₂_of_le k (show k ∈ Set.Ioc L' m from ⟨hk, hkm⟩) le_rfl) le_sup_left)
        exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp
          ((ShellField.measurable_eval x).comp (h.mono le_sup_right le_rfl)))
      let : MeasurableSpace (ℤ → ShellField d) := 𝒜
      exact modified_measurable_error M hmono z' hs.2.1 hr hrm hL'l hlr hgood hfar hfresh
    · refine modified_measurable_error M hmono z' hs.2.1 hr hrm hL'l hlr
        (Cutoff.measurableSet_lowerTailGoodSet d) (fun k _ x _ a c ↦ ?_)
        (fun k _ _ x a c ↦ ?_) <;>
      exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp
        ((ShellField.measurable_eval x).comp (measurable_pi_apply k)))
  have he := hmeas L le_rfl hs.2.2 (by omega)
  have hep := hmeas m hs.2.2 le_rfl (by omega)
  refine ⟨he.1, hep.1, he.2, hep.2, ?_⟩
  -- the moment bound
  set μ := M.P.toMeasure with hμ
  have hbound : ∀ r : ℤ, L ≤ r → l ≤ r → Measurable (locModifiedError M z' L' L r l) →
      eLpNorm (locModifiedError M z' L' L r l) 4 μ ≤
        ENNReal.ofReal (K * Real.sqrt M.gamma) := by
    intro r hr hlr hm
    set N := locModifiedShells M.gamma z' l r with hN
    have hNm : Measurable N := measurable_locModifiedShells _ _ _ _
    have hNmom : eLpNorm N 4 μ ≤ ENNReal.ofReal Cn := hshells M z' l r
    have hNfin : ∀ᵐ ω ∂μ, N ω ≠ ⊤ := by
      have h := hNmom.trans_lt ENNReal.ofReal_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal four_ne_zero ENNReal.ofNat_ne_top
        hNm.aestronglyMeasurable] at h
      simp only [enorm_eq_self, ENNReal.toReal_ofNat] at h
      rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h
      filter_upwards [ae_lt_top (hNm.pow_const (4 : ℝ)) h.ne] with ω hω htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hω
      exact lt_irrefl _ hω
    set E : (ℤ → ShellField d) → ℝ := TwoLevel.cubeError M (1 / 64) z' l r with hE
    set Nr : (ℤ → ShellField d) → ℝ := fun ω ↦ (N ω).toReal with hNr
    set c : ℝ := M.gamma * |Real.log M.gamma| ^ 2 with hcdef
    have hc0 : 0 ≤ c := mul_nonneg hγ0.le (sq_nonneg _)
    set G : (ℤ → ShellField d) → ℝ := E + Real.sqrt M.gamma • Nr + fun _ ↦ c with hG
    have hae : ∀ᵐ ω ∂μ, ‖locModifiedError M z' L' L r l ω‖ ≤ ‖(Cp • G) ω‖ := by
      filter_upwards [Cutoff.ae_lowerTailGood M, hNfin] with ω hω hfin
      have h := hpoint M hcs hγp' z' L' L r l hL'l hs.2.1 hr hlr ω hω hfin
      have h0 : 0 ≤ locModifiedError M z' L' L r l ω :=
        homogErrorS_nonneg (by norm_num) _ _ _ _ _
      rw [Real.norm_of_nonneg h0]
      exact (h.trans_eq rfl).trans (Real.le_norm_self _)
    have hEmom : eLpNorm E 4 μ ≤ ENNReal.ofReal (2 * Ce * Real.sqrt M.gamma) := by
      have h4 : (4 : ℝ) ≤ (Ce * M.gamma)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (mul_pos hCe0 hγ0)]
        refine (mul_le_mul_of_nonneg_left hγC hCe0.le).trans_eq ?_
        field_simp
      have h := hmom' z' l r hlr 4 (by norm_num) h4
      rw [ENNReal.ofReal_ofNat, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
      exact h.trans_eq (congrArg _ (by ring))
    have hNrmom : eLpNorm Nr 4 μ ≤ ENNReal.ofReal Cn := by
      refine (eLpNorm_mono_enorm_ae hNm.ennreal_toReal.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hNmom
      rw [enorm_eq_self, Real.enorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have hcmom : eLpNorm (fun _ : ℤ → ShellField d ↦ c) 4 μ =
        ENNReal.ofReal c := by
      rw [eLpNorm_const c four_ne_zero (IsProbabilityMeasure.ne_zero μ), measure_univ,
        ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hc0]
    have hsmul : eLpNorm (Real.sqrt M.gamma • Nr) 4 μ ≤
        ENNReal.ofReal (Real.sqrt M.gamma * Cn) := by
      refine eLpNorm_const_smul_le.trans ?_
      rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact mul_le_mul' le_rfl hNrmom
    have hGmom : eLpNorm G 4 μ ≤ ENNReal.ofReal
        (2 * Ce * Real.sqrt M.gamma + Real.sqrt M.gamma * Cn + 16 * Real.sqrt M.gamma) := by
      have h1 : 0 ≤ 2 * Ce * Real.sqrt M.gamma := by positivity
      have h2 : 0 ≤ Real.sqrt M.gamma * Cn := mul_nonneg (Real.sqrt_nonneg _) hCn
      rw [ENNReal.ofReal_add (add_nonneg h1 h2) (by positivity), ENNReal.ofReal_add h1 h2]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add
        ((eLpNorm_add_le (by norm_num)).trans (add_le_add hEmom hsmul)) ?_)
      rw [hcmom]
      exact ENNReal.ofReal_le_ofReal (modified_gamma_log_le hγ0 hγ1)
    refine (eLpNorm_mono_ae hm.aestronglyMeasurable hae).trans
      (eLpNorm_const_smul_le.trans ?_)
    rw [Real.enorm_of_nonneg hCp]
    refine (mul_le_mul' le_rfl hGmom).trans_eq ?_
    rw [← ENNReal.ofReal_mul hCp, hK]
    exact congrArg _ (by ring)
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg hK0 (Real.sqrt_nonneg _))
    (mul_nonneg hK0 (Real.sqrt_nonneg _))]
  exact add_le_add (hbound L le_rfl (by omega) he.2) (hbound m hs.2.2 (by omega) hep.2)

end AnomalousScaling.LocalStability
