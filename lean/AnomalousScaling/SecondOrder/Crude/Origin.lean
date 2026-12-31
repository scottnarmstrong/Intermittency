module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.SecondOrder.Crude.Window
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Root.Near.Radius

/-!
# The child at the origin

The weight `X = d e^{2|T_s|}` of the child of a two-level configuration, and the bound
`E ⨍_{y} e^{2p|T_s|} |r_{s,y}|^p ≤ (‖X‖ 𝔫)^p S_p(L_{s-1})` on its cells which follows from the
weighted moment of its two-level pair (`sections/11-second-order.tex:162-168`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

private theorem so_continuous_opNorm : Continuous fun A : Fin d → Fin d → ℝ ↦
    matrixOperatorNorm (Matrix.of A) :=
  (show Continuous fun B : Mat d ↦ matrixOperatorNorm B from by
    unfold matrixOperatorNorm
    exact continuous_norm.comp (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (n := Fin d)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_id (X := Fin d → Fin d → ℝ))

/-- Measurability of `e^{2p|T_s|} |r_{s,y}|^p`. -/
theorem so_aemeasurable_term [NeZero d] (M : ABKModel d) {n k l : ℤ} (hk : n + 2 ≤ k)
    (hkl : k ≤ l) (e' : Vec d) (y : Fin d → ℤ) (p : ℝ) :
    AEMeasurable (fun ω ↦ Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl y ω)) *
      vecNorm (soRem M hk hkl e' y ω) ^ p) M.P.toMeasure := by
  have hT : AEMeasurable (fun ω i j ↦ soFresh M hk hkl y ω i j) M.P.toMeasure :=
    Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ)
      (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _ (soFresh_domain hk hkl y)).1
  have hTe : ∀ i j, AEMeasurable (fun ω ↦ soFresh M hk hkl y ω i j) M.P.toMeasure := fun i j ↦
    (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hT)
  have heta : ∀ {c : ℤ} (hc : n + 2 ≤ c) j, Measurable fun ω ↦ soEta M hc e' y ω j := by
    intro c hc j
    change Measurable fun ω ↦
      ∑ i, cellMatrix M.nu_pos hc (sub_soCentre_mem hc y) ω i j * e' i
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_cellMatrix M.nu_pos hc (sub_soCentre_mem hc y) i j).mul_const _
  have hr : AEMeasurable (fun ω ↦ soRem M hk hkl e' y ω) M.P.toMeasure := by
    refine aemeasurable_pi_iff.2 fun j ↦ ?_
    change AEMeasurable (fun ω ↦ soEta M (hk.trans hkl) e' y ω j -
      ∑ i, ((1 : Mat d) i j + soFresh M hk hkl y ω i j) * soEta M hk e' y ω i) M.P.toMeasure
    exact (heta _ j).aemeasurable.sub (Finset.aemeasurable_fun_sum _ fun i _ ↦
      (aemeasurable_const.add (hTe i j)).mul (heta hk i).aemeasurable)
  have hn : AEMeasurable (fun ω ↦ matrixOperatorNorm (soFresh M hk hkl y ω)) M.P.toMeasure :=
    so_continuous_opNorm.measurable.comp_aemeasurable hT
  exact (Real.measurable_exp.comp_aemeasurable (hn.const_mul _)).mul
    ((AnomalousScaling.Root.rootNear_continuous_vecNorm.measurable.comp_aemeasurable hr).pow_const _)

/-- The weight `d e^{2|T|}` of a child: it is measurable with respect to the shells above the
child, and its moments are bounded by those of the fresh matrix. -/
theorem so_weight [NeZero d] (M : ABKModel d) {n k0 k l : ℤ}
    (hs : n + 2 ≤ k0 ∧ k0 ≤ k ∧ k ≤ l) (i : pairIndex d n k0 k l) {q CE : ℝ} (hq : 1 ≤ q)
    (hCE : 1 ≤ CE)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * q *
      matrixOperatorNorm (blockFresh M hs i ω))) ∂M.P.toMeasure ≤ ENNReal.ofReal CE) :
    let X := fun ω ↦ ENNReal.ofReal
      ((d : ℝ) * Real.exp (2 * matrixOperatorNorm (blockFresh M hs i ω)))
    Measurable[sigmaGT M k] X ∧
      eLpNorm X (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (d * CE) := by
  intro X
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hf : Continuous fun A : Fin d → Fin d → ℝ ↦ ENNReal.ofReal
      ((d : ℝ) * Real.exp (2 * matrixOperatorNorm (Matrix.of A))) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul so_continuous_opNorm)))
  have hT : Measurable[sigmaIoc M (l - (l - k).toNat) l] (blockFresh M hs i) :=
    (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _
      (subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1))).1
  have hk : l - ((l - k).toNat : ℤ) = k := by have := hs.2.2; omega
  have hle : sigmaIoc M (l - (l - k).toNat) l ≤ sigmaGT M k := by
    rw [hk]
    exact sup_le_sup (iSup₂_le fun j hj ↦ le_iSup₂_of_le j hj.1 le_rfl) le_rfl
  have hXm : AEMeasurable X M.P.toMeasure :=
    hf.measurable.comp_aemeasurable
      (Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ) hT)
  have hTk : Measurable[sigmaGT M k, MeasurableSpace.pi]
      fun ω (a b : Fin d) ↦ blockFresh M hs i ω a b :=
    Measurable.mono (ma := sigmaIoc M (l - (l - k).toNat) l)
      (f := fun ω (a b : Fin d) ↦ blockFresh M hs i ω a b) hT hle le_rfl
  refine ⟨hf.measurable.comp hTk, ?_⟩
  rw [eLpNorm_completedLaw M hXm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      hXm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hpow : ∀ ω, ‖X ω‖ₑ ^ q = ENNReal.ofReal ((d : ℝ) ^ q) * ENNReal.ofReal
      (Real.exp (2 * q * matrixOperatorNorm (blockFresh M hs i ω))) := fun ω ↦ by
    rw [enorm_eq_self, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd0 (Real.exp_nonneg _)) hq0.le,
      Real.mul_rpow hd0 (Real.exp_nonneg _), ← Real.exp_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hd0 _),
      show 2 * matrixOperatorNorm (blockFresh M hs i ω) * q =
        2 * q * matrixOperatorNorm (blockFresh M hs i ω) by ring]
  simp only [hpow]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hle' : ENNReal.ofReal ((d : ℝ) ^ q) * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * q *
      matrixOperatorNorm (blockFresh M hs i ω))) ∂M.P.toMeasure ≤
        ENNReal.ofReal (d * CE) ^ q := by
    refine (mul_le_mul' le_rfl hexp).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd0 _),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd0 (by linarith only [hCE])) hq0.le,
      Real.mul_rpow hd0 (by linarith only [hCE])]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd0 _))
    exact (Real.rpow_one CE).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hCE hq)
  refine (ENNReal.rpow_le_rpow hle' (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- The bound on the child at the origin, from the weighted moment of its two-level pair. -/
theorem so_origin [NeZero d] (M : ABKModel d) {n k0 k l : ℤ}
    (hs : n + 2 ≤ k0 ∧ k0 ≤ k ∧ k ≤ l) (i : pairIndex d n k0 k l) (Cδ : ℝ)
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (e' : Vec d) {p : ℝ} (hp : 0 < p)
    [Fintype (cellIndex d n (k - 2))] {q B S : ℝ≥0∞}
    (hsize : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      normalizedSize (sigmaBar M) Cδ k (cube (latticePt n i.1.1) k) (twoW M hs i ω ξ)
        (twoG M n k l i.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ))
    (hmom : ∀ (φ : (ℤ → ShellField d) → Vec d →ₗ[ℝ] H1Function (childWindow hs i).carrier)
        (g : (ℤ → ShellField d) → Vec d →ₗ[ℝ] (Vec d → Vec d)),
      (∀ ω ξ, IsAdmissiblePair (childWindow hs i)
        (coeffField M.nu (childWindow hs i).scale ω) (φ ω ξ) (g ω ξ)) →
      (∀ ω ξ, normalizedSize (sigmaBar M) Cδ (childWindow hs i).scale (childWindow hs i).carrier
        (φ ω ξ).toFun (g ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) →
      ∀ v : (ℤ → ShellField d) → (Fin d → ℤ) → Vec d,
      (∀ ω z, z ∈ cellIndex d n (k - 2) → ∀ ξ,
        vecDot (v ω z) ξ = vecDot e' (volumeAverageVec (cube ((childWindow hs i).centre +
          (3 : ℝ) ^ n • fun j ↦ (z j : ℝ)) n) (φ ω ξ).grad)) →
      ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M k] X →
        (∫⁻ ω, X ω ^ p * ENNReal.ofReal ((∑ᶠ z ∈ cellIndex d n (k - 2), vecNorm (v ω z) ^ p) /
          (cellIndex d n (k - 2)).ncard) ∂completedLaw M) ≤
          (eLpNorm X q (completedLaw M) * B) ^ p * S)
    {A : ℝ≥0∞}
    (hXm : Measurable[sigmaGT M k] fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
      ((d : ℝ) * Real.exp (2 * matrixOperatorNorm (blockFresh M hs i ω))))
    (hXq : eLpNorm (fun ω ↦ ENNReal.ofReal
      ((d : ℝ) * Real.exp (2 * matrixOperatorNorm (blockFresh M hs i ω)))) q (completedLaw M) ≤ A) :
    ∫⁻ ω, ENNReal.ofReal ((∑ u : cellIndex d n (k - 2),
        Real.exp (2 * p * matrixOperatorNorm
            (soFresh M (hs.1.trans hs.2.1) hs.2.2 (i.1.1 + u.1) ω)) *
          vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + u.1) ω) ^ p) /
        Fintype.card (cellIndex d n (k - 2))) ∂M.P.toMeasure ≤ (A * B) ^ p * S := by
  obtain ⟨φ, g, κ, hadm, hsz, hv, hκ⟩ := so_window_pair M hs i Cδ Y e'
  have hmain := hmom φ g hadm hsz
    (fun ω z ↦ κ ω • soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + z) ω) hv _ hXm
  refine le_trans (le_of_eq ?_) (hmain.trans
    (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' hXq le_rfl) hp.le) le_rfl))
  obtain ⟨F, hF⟩ : ∃ F : (ℤ → ShellField d) → ℝ≥0∞, F = fun ω ↦
      ENNReal.ofReal ((∑ u : cellIndex d n (k - 2),
        Real.exp (2 * p * matrixOperatorNorm
            (soFresh M (hs.1.trans hs.2.1) hs.2.2 (i.1.1 + u.1) ω)) *
          vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + u.1) ω) ^ p) /
        Fintype.card (cellIndex d n (k - 2))) := ⟨_, rfl⟩
  have hFm : AEMeasurable F M.P.toMeasure := by
    rw [hF]
    simp only [div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun u _ ↦
      so_aemeasurable_term M _ _ e' _ p).mul_const _).ennreal_ofReal
  have hcompl : ∫⁻ ω, F ω ∂completedLaw M = ∫⁻ ω, F ω ∂M.P.toMeasure := by
    have h := eLpNorm_completedLaw M hFm 1
    have hFc : @AEStronglyMeasurable _ _ _ (completedSigma M) (completedSigma M) F
        (completedLaw M) :=
      (show @AEMeasurable _ _ _ (completedSigma M) F (completedLaw M) from
        hFm.nullMeasurable.measurable'.aemeasurable).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hFc,
      eLpNorm_one_eq_lintegral_enorm hFm.aestronglyMeasurable] at h
    simpa only [enorm_eq_self] using h
  refine (congrArg (fun f ↦ ∫⁻ ω, f ω ∂M.P.toMeasure) hF).symm.trans (hcompl.symm.trans ?_)
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ ω ∂completedLaw M, κ ω = (d : ℝ)⁻¹ := by
    have h : ∀ᵐ ω ∂M.P.toMeasure, κ ω = (d : ℝ)⁻¹ := hsize.mono fun ω h ↦ hκ ω h
    exact h
  filter_upwards [hae] with ω hω
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsum : (∑ᶠ z ∈ cellIndex d n (k - 2), vecNorm
        (κ ω • soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + z) ω) ^ p) =
      ((d : ℝ)⁻¹) ^ p * ∑ u : cellIndex d n (k - 2),
        vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + u.1) ω) ^ p := by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsm : ∀ v : Vec d, vecNorm ((d : ℝ)⁻¹ • v) = (d : ℝ)⁻¹ * vecNorm v := fun v ↦ by
      rw [vecNorm, vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hd0).le]
    rw [hω, hsm, Real.mul_rpow (inv_pos.2 hd0).le (vecNorm_nonneg _)]
  have hterm : (∑ u : cellIndex d n (k - 2), Real.exp (2 * p * matrixOperatorNorm
        (soFresh M (hs.1.trans hs.2.1) hs.2.2 (i.1.1 + u.1) ω)) *
        vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + u.1) ω) ^ p) =
      Real.exp (2 * p * matrixOperatorNorm (blockFresh M hs i ω)) *
        ∑ u : cellIndex d n (k - 2),
          vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + u.1) ω) ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [soFresh_child M hs i u.2 ω]
  have hcard : (cellIndex d n (k - 2)).ncard = Fintype.card (cellIndex d n (k - 2)) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hF]
  dsimp only
  rw [hsum, hterm, hcard,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd0.le (Real.exp_nonneg _)) hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hd0.le (Real.exp_nonneg _)) _),
    Real.mul_rpow hd0.le (Real.exp_nonneg _), ← Real.exp_mul,
    show 2 * matrixOperatorNorm (blockFresh M hs i ω) * p =
      2 * p * matrixOperatorNorm (blockFresh M hs i ω) by ring, Real.inv_rpow hd0.le]
  have hdp : (d : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
  congr 1
  field_simp

end AnomalousScaling.SecondOrder
