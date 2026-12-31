module

public import AnomalousScaling.Weighted.Leaf.Fields
public import AnomalousScaling.Weighted.GoodChild.Regularity
public import AnomalousScaling.Weighted.Defs.Continuity
public import Algsuperdiff.Section4.Support.AffineExcess
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Weighted.Recursion.OneLevel
import AnomalousScaling.Weighted.GoodChild.Defect
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# Good children of a perturbed parent

Centering the perturbation on each good cube yields the slope, excess,
and oscillation estimates in AZ 08:666–672.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Prelim
open Algsuperdiff.Section4.Support

/-- The window radius (2\theta_1) expressed in the normalized derivative size
at a scale between the parent and child. -/
theorem leaf_thetaOne_gauge {γ cstar cT σ : ℝ} (hγ : 0 < γ) (hcstar : 0 < cstar)
    (hcT : 0 ≤ cT) {h : ℕ} (hh : 0 < h) {i m : ℤ} (him : m - h ≤ i)
    (hσ : σ⁻¹ * (3 : ℝ) ^ (γ * (i : ℝ)) ≤
      3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (hpow : (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2) :
    σ⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) * (2 * thetaOne cT cstar γ h) ≤
      6 * cT * (h : ℝ)⁻¹ := by
  have he : γ * (m : ℝ) = γ * i + γ * ((m : ℝ) - i) := by ring
  have hc : (m : ℝ) - i ≤ h := by exact_mod_cast (show m - i ≤ (h : ℤ) by omega)
  have hlo : (3 : ℝ) ^ (γ * ((m : ℝ) - i)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hc hγ.le)).trans hpow
  have hθ : 0 ≤ thetaOne cT cstar γ h := by unfold thetaOne; positivity
  have hrw : cstar ^ (-(1 / 2 : ℝ)) = (Real.sqrt cstar)⁻¹ := by
    rw [Real.rpow_neg hcstar.le, Real.sqrt_eq_rpow]
  have hprod : Real.sqrt cstar ≠ 0 := (Real.sqrt_pos.2 hcstar).ne'
  have hgprod : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.2 hγ).ne'
  calc
    _ = (σ⁻¹ * (3 : ℝ) ^ (γ * (i : ℝ))) *
        (3 : ℝ) ^ (γ * ((m : ℝ) - i)) * (2 * thetaOne cT cstar γ h) := by
      rw [he, Real.rpow_add three_pos]
      ring
    _ ≤ (3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) *
        2 * (2 * thetaOne cT cstar γ h) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hσ hlo (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [hrw, thetaOne]
      field_simp
      ring

/-- The deterministic constants of the weighted recursion also give the good
child bounds for the perturbed affine solutions in the robust mean. -/
theorem exists_leaf_good_child (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ Csl Cex cb γ₀ : ℝ, 1 ≤ Csl ∧ 1 ≤ Cex ∧ cb ∈ Set.Ioc 0 1 ∧
      γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {κ γ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {Cδ cT : ℝ}, 1 ≤ Cδ → cT ∈ Set.Ioc 0 cb →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) →
      (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 →
      ∀ (w : Window d) (j : Fin d → ℤ) (hj : j ∈ cellIndex d 0 h)
        (ω : ℤ → ShellField d),
      let v := childWindow h w j
      let σ := sigmaBar M
          ∀ (K : Vec d → Mat d), K ∈ w.perturbations γ (2 * thetaOne cT cstar γ h) →
      ω ∉ badEvent M.nu σ cb h v →
      ∀ (u : H1Function w.carrier), IsAdmissiblePair w (fun x ↦ coeffField M.nu w.scale ω x + K x) u (fun _ ↦ 0) →
      normalizedSize σ Cδ w.scale w.carrier u.toFun (fun _ ↦ 0) ≤ 1 →
      let uV := u.restrict (isDomain_window v).1 (carrier_childWindow_subset hj)
      let B := rotCube v.rot v.centre (v.scale + 1)
      vecNorm (affineSlope v.carrier (isDomain_window v) uV.toScalarL2) ≤ Csl ∧
      affineExcess v.carrier uV.toFun + Csl *
          (defectObservable v (coeffField M.nu v.scale ω)).toReal ≤
        Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹) ∧
      defectObservable v (coeffField M.nu v.scale ω) ≠ ⊤ ∧
      cubeOscillation B (v.scale + 1) u.toFun ≤ Cex := by
  obtain ⟨Csl, E, cb, csl, Cpe, cpe, hCsl, hE, hcb, hcsl, hCpe, hcpe, hcbs, hcbp,
    hpert, hreg, _⟩ := exists_weighted_oneLevel d hd hcstar
  obtain ⟨Cd, hCd, hdef⟩ := exists_defectObservable_le_homogErrorS d hd
  obtain ⟨_, _, hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γD, hγD, hdiff⟩ := hdiff cstar hcstar
  let Cex := E + Csl * (2 * Cd)
  have hEC : E ≤ Cex := le_add_of_nonneg_right (by positivity)
  refine ⟨Csl, Cex, cb, min γD (1 / 256), hCsl, hE.trans hEC, hcb,
    ⟨lt_min hγD.1 (by norm_num), min_le_right _ _⟩, ?_⟩
  intro κ γ hκ hγ M hM Cδ cT hCδ hcT h hh hCex hpow w j hj ω v σ K hK hbad u hu hN uV B
  have hγ' := hγ.2.trans (min_le_left _ _)
  have hγ'' : γ ∈ Set.Ioc (0 : ℝ) (1 / 256) := ⟨hγ.1, hγ.2.trans (min_le_right _ _)⟩
  have hσ (i : ℤ) : 0 < σ i := (Annealed.sigmaBar M i).2
  have hh₁ : 1 ≤ (h : ℝ) := hE.trans (hEC.trans hCex)
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh₁
  have hhn : 0 < h := Nat.cast_pos.1 hh₀
  have hhi : (h : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh₁
  have hθ : 0 ≤ 2 * thetaOne cT cstar γ h := by
    have := hcT.1
    unfold thetaOne
    positivity
  let A : CoeffField d := fun x ↦ coeffField M.nu w.scale ω x + K x
  have hu' : IsAdmissiblePair w A u (fun _ ↦ 0) := by
    exact hu
  obtain ⟨ha, hAs⟩ := leaf_elliptic_perturbation M.nu_pos w ω hK
  have hsize (i : ℤ) (hi : v.scale ≤ i) :
      (σ i)⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * (2 * thetaOne cT cstar γ h) ≤
        6 * cT * (h : ℝ)⁻¹ :=
    leaf_thetaOne_gauge hγ.1 hcstar hcT.1.le hhn hi
      (((hdiff γ M hM).2 hγ' i i le_rfl).2.2) hpow
  have hb (i : ℤ) (hi : i ∈ Finset.Icc v.scale w.scale) : badError M.nu σ h v i ω ≤ cb / h := by
    apply le_of_not_gt
    refine fun hlt ↦ hbad ⟨i, ?_, hlt⟩
    rwa [show v.scale + (h : ℤ) = w.scale by change w.scale - (h : ℤ) + h = _; omega]
  have hsmall : ∀ i ∈ Finset.Icc v.scale (w.scale - 1), ∃ H : Mat d, matTranspose H = -H ∧
      homogErrorS (1 / 32) v.rot v.centre i (fun x ↦ A x - H) (σ i) ≤ csl * (h : ℝ)⁻¹ := by
    intro i hi
    obtain ⟨hil, hiu⟩ := Finset.mem_Icc.1 hi
    let Q := rotCube v.rot v.centre i
    have hQ := rotCube_isDomain v.rot.2 v.centre i
    have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
    have hQw : Q ⊆ w.carrier := rotCube_child_subset hj (.inl hiu)
    have hQu := hQw.trans (subset_closure.trans (leaf_closure_carrier_subset w))
    obtain ⟨hKr, hKsize⟩ :=
      leaf_skewSize_of_perturbation hθ (hσ i) hK (show i ≤ w.scale by omega) hQu
    let H₁ := volumeAverageMat Q (fun x ↦ coeffField M.nu w.scale ω x - coeffField M.nu i ω x)
    let H₂ := volumeAverageMat Q K
    have hH₁ : matTranspose H₁ = -H₁ := by
      apply matTranspose_volumeAverageMat_of_skew hQ.1.measurableSet
      intro x _
      ext k l
      change coeffField M.nu w.scale ω x l k - coeffField M.nu i ω x l k =
        -(coeffField M.nu w.scale ω x k l - coeffField M.nu i ω x k l)
      linarith only [coeffField_add_swap M.nu w.scale ω x k l, coeffField_add_swap M.nu i ω x k l]
    have hH₂ : matTranspose H₂ = -H₂ :=
      matTranspose_volumeAverageMat_of_skew hQ.1.measurableSet hKr.1
    let a₁ : CoeffField d := fun x ↦ coeffField M.nu w.scale ω x - H₁
    have hnH₁ : matTranspose (-H₁) = -(-H₁) := by
      change (-H₁).transpose = -(-H₁)
      rw [Matrix.transpose_neg, show H₁.transpose = -H₁ from hH₁]
    have ha₁ : IsUniformlyElliptic Q a₁ := by
      have ha₀ := coeffField_isUniformlyElliptic M.nu_pos w.scale ω hQ.2.1
      simpa only [a₁, sub_eq_add_neg] using ha₀.add_constant_skew hnH₁
    have herr : homogErrorS (1 / 32) v.rot v.centre i a₁ (σ i) ≤ cb / h := by
      have hh' : v.scale + (h : ℤ) = w.scale := by change w.scale - (h : ℤ) + h = _; omega
      have hb' := hb i (Finset.mem_Icc.2 ⟨hil, by omega⟩)
      rw [badError_of_lt M.nu σ (h := h) (v := v) (by omega) ω, hh'] at hb'
      exact hb'
    have h1 : cb / (h : ℝ) ≤ 1 := (div_le_iff₀ hh₀).2 (by simpa only [one_mul] using hcb.2.trans hh₁)
    have hk : skewSize (σ i) i Q K ≤ ENNReal.ofReal cpe := by
      refine hKsize.trans (ENNReal.ofReal_le_ofReal ((hsize i hil).trans ?_))
      calc
        _ ≤ 6 * cb * (h : ℝ)⁻¹ := by gcongr; exact hcT.2
        _ ≤ 8 * cb := by
          calc
            _ ≤ 6 * cb * 1 := mul_le_mul_of_nonneg_left hhi (mul_nonneg (by norm_num) hcb.1.le)
            _ ≤ _ := by linarith only [hcb.1]
        _ ≤ _ := hcbp
    have hherr := hpert v.rot v.rot.2 v.centre i a₁ ha₁ (σ i) (hσ i) K hKr hk (herr.trans h1)
    refine ⟨H₁ + H₂, ?_, ?_⟩
    · change (H₁ + H₂).transpose = -(H₁ + H₂)
      rw [Matrix.transpose_add, show H₁.transpose = -H₁ from hH₁,
        show H₂.transpose = -H₂ from hH₂, neg_add]
    · have heq : (fun x ↦ a₁ x + (K x - H₂)) = fun x ↦ A x - (H₁ + H₂) :=
        funext fun _ ↦ by dsimp only [a₁, A]; abel
      change homogErrorS (1 / 32) v.rot v.centre i (fun x ↦ a₁ x + (K x - H₂)) (σ i) ≤ _ at hherr
      rw [heq] at hherr
      refine hherr.trans ?_
      have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKsize
      have hnon : 0 ≤ (σ i)⁻¹ * 3 ^ (γ * (w.scale : ℝ)) * (2 * thetaOne cT cstar γ h) :=
        mul_nonneg (mul_nonneg (inv_nonneg.2 (hσ i).le) (Real.rpow_nonneg zero_le_three _)) hθ
      rw [ENNReal.toReal_ofReal hnon] at hs
      have hp : (skewSize (σ i) i Q K).toReal ≤ 8 * cb * (h : ℝ)⁻¹ :=
        (hs.trans (hsize i hil)).trans (mul_le_mul_of_nonneg_right
          (by linarith only [hcT.2, hcb.1]) (by positivity))
      calc
        _ ≤ 2 * (cb / h) + Cpe * (8 * cb * (h : ℝ)⁻¹) := by gcongr
        _ = ((2 + 8 * Cpe) * cb) * (h : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcbs (by positivity)
  obtain ⟨hslope, hE₀, hBN⟩ := hreg hκ hγ'' M hM hCδ hh (hEC.trans hCex) w j hj A ha hAs
    hsmall u (fun _ ↦ 0) hu' hN
  let aV := coeffField M.nu v.scale ω
  have hV := isDomain_window v
  have haV : IsUniformlyElliptic v.carrier aV :=
    coeffField_isUniformlyElliptic M.nu_pos v.scale ω hV.2.1
  have hsym : ∀ x, symmPart (aV x) = M.nu • (1 : Mat d) := fun x ↦ by
    ext i j
    change (aV x i j + aV x j i) / 2 = M.nu * (1 : Mat d) i j
    linarith only [coeffField_add_swap M.nu v.scale ω x i j]
  have hχ := hdef v aV haV M.nu M.nu_pos (Filter.Eventually.of_forall hsym) 0
    (by simp [matTranspose]) (σ v.scale) (hσ v.scale)
  simp only [sub_zero] at hχ
  have htop' : v.scale + (h : ℤ) = w.scale := by change w.scale - (h : ℤ) + h = _; omega
  have he := hb w.scale (Finset.mem_Icc.2 ⟨by change w.scale - (h : ℤ) ≤ _; omega, le_rfl⟩)
  rw [← htop', badError_top] at he
  let e := homogErrorS (1 / 16) v.rot v.centre v.scale aV (σ v.scale)
  have he₁ : e ≤ (h : ℝ)⁻¹ :=
    ((homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) _ _ _ aV _).trans he).trans
      (by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) hcb.2)
  have he₀ : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have hdt : defectObservable v aV ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ
  have hdle : (defectObservable v aV).toReal ≤ 2 * Cd * (h : ℝ)⁻¹ := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ).trans ?_
    have hn : 0 ≤ Cd * e * (1 + e) := by positivity
    change (ENNReal.ofReal (Cd * e * (1 + e))).toReal ≤ _
    rw [ENNReal.toReal_ofReal hn]
    calc
      _ ≤ Cd * (h : ℝ)⁻¹ * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left he₁ (by positivity))
          (by linarith only [he₁, hhi]) (by positivity) (by positivity)
      _ = _ := by ring
  have hsum : (h : ℝ)⁻¹ ≤ (3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹ := by
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-((h : ℝ) / 4))
    have := inv_nonneg.2 (zero_le_one.trans hCδ)
    linarith
  refine ⟨hslope, ?_, hdt, ?_⟩
  · have H := add_le_add hE₀ (mul_le_mul_of_nonneg_left hdle (zero_le_one.trans hCsl))
    refine H.trans ?_
    dsimp only [Cex]
    rw [add_mul]
    exact add_le_add_right (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)) _
  · have heq : (3 : ℝ) ^ (-(v.scale + 1)) = (3 : ℝ) ^ (-v.scale) / 3 := by
      rw [show -(v.scale + 1) = -v.scale - 1 by omega, zpow_sub_one₀ (three_ne_zero' ℝ), div_eq_mul_inv]
    unfold cubeOscillation
    rw [heq]
    calc
      _ ≤ (3 : ℝ) ^ (-v.scale) *
          normalizedL2On B (fun x ↦ u.toFun x - volumeAverage B u.toFun) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_self (zpow_nonneg zero_le_three _) (by norm_num)) (by unfold normalizedL2On; positivity)
      _ ≤ E := hBN
      _ ≤ Cex := hEC

end AnomalousScaling.Weighted
