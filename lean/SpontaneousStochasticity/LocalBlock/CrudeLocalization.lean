module

public import SpontaneousStochasticity.LocalBlock.FinePairing
public import SpontaneousStochasticity.LocalBlock.PartitionIntegral
import SpontaneousStochasticity.LocalBlock.TestProduct
import SpontaneousStochasticity.Pairing.Characterization
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Pointwise localization of the top score into fine pairing pieces -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Blocksetup Interfaces.Dirmean Pairing PairingScaling
open scoped ENNReal

private theorem localBlock_translateBump_support {d : ℕ} (m : ℤ)
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump m C ψ) (z : Vec d) :
    tsupport (fun x => ψ (x - z)) ⊆ openCube z ((3 : ℝ) ^ m) := by
  intro x hx
  have hc : Continuous (fun x : Vec d => x - z) := continuous_id.sub continuous_const
  have hxs := (tsupport_comp_subset_preimage (f := fun x : Vec d => x - z) ψ hc) hx
  have ht := hψ.2.2.1 hxs
  apply Set.mem_pi.2
  intro i hi
  have hti := Set.mem_pi.1 ht i hi
  change 0 - (2 / 3 * (3 : ℝ) ^ m) / 2 < x i - z i ∧
    x i - z i < 0 + (2 / 3 * (3 : ℝ) ^ m) / 2 at hti
  change z i - (3 : ℝ) ^ m / 2 < x i ∧ x i < z i + (3 : ℝ) ^ m / 2
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  exact ⟨by linarith only [hti.1, hm], by linarith only [hti.2, hm]⟩

private theorem localBlock_fineParent_subset {d : ℕ} {a L : ℝ} (ha : 0 < a) (hL : a * 2 ≤ L)
    {z y : Vec d} (h : (openCube y a ∩ openCube z L).Nonempty) :
    openCube y (3 * a) ⊆ openCube z (3 * L) := by
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨x, hxy, hxz⟩ := h
  intro w hw
  rw [Classical.openCube_eq_supBall _ (by positivity)] at hw ⊢
  rw [Classical.openCube_eq_supBall _ ha] at hxy
  rw [Classical.openCube_eq_supBall _ hL₀] at hxz
  simp only [Metric.mem_ball] at *
  have ht := (dist_triangle w y z).trans (add_le_add_right (dist_triangle y x z) _)
  rw [dist_comm y x] at ht
  linarith only [ht, hw, hxy, hxz, hL]

private theorem localBlock_bound_three_multipliers {x b s y : ℝ} {S : ℝ≥0∞}
    {U V : ℝ≥0∞} (hs : 0 ≤ s) (hb : 0 ≤ b) (hx : x ≤ max y 0)
    (hu : U.toReal ≤ b) (hv : V.toReal ≤ b) :
    x * s * U.toReal * V.toReal * S.toReal ≤ max y 0 * s * b ^ 2 * S.toReal := by
  calc
    _ ≤ max y 0 * s * b * b * S.toReal :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hx hs) hu ENNReal.toReal_nonneg (by positivity))
        hv ENNReal.toReal_nonneg (by positivity)) ENNReal.toReal_nonneg
    _ = _ := by ring

/-- On a regular sample, the finite localization in sections/05-contraction.tex:461
holds once the upper-band multiplier is bounded on each participating fine
window. The result keeps the exact volume factor and the actual fine scores. -/
theorem localBlock_crudeLocalization (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m h : ℤ) (_hh : 1 ≤ h)
      (z : Vec d) (ω : OmegaReg d γ) (Cψ : ℝ) (ψ : Vec d → ℝ),
      isDirichletCellBump m Cψ ψ →
      let β := Creg * Real.sqrt γ
      let Qt := openCube z ((3 : ℝ) ^ (m + h))
      let a := (3 : ℝ) ^ m
      let b := (3 : ℝ) ^ (m - 1)
      let s := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let H : CoeffField d := fun x => finiteShellIncrement ω.1 m (m + h) x
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      ∀ B : ℝ, 0 ≤ B →
      ∃ S : Finset (Fin d → ℤ),
        (∀ l, l ∈ S ↔ (openCube (b • (fun i => (l i : ℝ))) a ∩ Qt).Nonempty) ∧
        ((∀ l ∈ S, let y : Vec d := b • (fun i => (l i : ℝ))
            let U := openCube y ((3 : ℝ) ^ (m + 1))
            (3 + ENNReal.ofReal C * forcingHolderGauge m s U H).toReal ≤ B ∧
            (3 + ENNReal.ofReal C * forcingHolderGauge m s U (-H)).toReal ≤ B) →
          localPairingRandomScore hP Creg (m + h) ν z ω.1 ≤
            ENNReal.ofReal ((volume (openCube z a)).toReal / (volume Qt).toReal *
              (max Cψ 0) * (s / st) * B ^ 2 *
              ∑ l ∈ S, (localPairingRandomScore hP Creg m ν (b • fun i => (l i : ℝ)) ω.1).toReal)) := by
  obtain ⟨C, hC, hpair⟩ := localBlock_finePairing d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν Creg m h hh z ω Cψ ψ hψ β Qt a b s st H
    hβ₀ hβ₁ hβγ hscale hcomp B hB
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < (3 : ℝ) ^ (m + h) := by positivity
  obtain ⟨S, hS, hsum⟩ := localBlock_finitePartition_sum m Cψ ψ hψ z hL
  refine ⟨S, hS, fun hG => ?_⟩
  let V := openCube z ((3 : ℝ) ^ (m + h + 1))
  let q := (volume (openCube z a)).toReal
  let t := (volume Qt).toReal
  have hq : 0 < q := by
    dsimp only [q]
    rw [Classical.volume_openCube_side z ha, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have ht : 0 < t := by
    dsimp only [t, Qt]
    rw [Classical.volume_openCube_side z hL, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let c (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
  let χ (l : Fin d → ℤ) (x : Vec d) := ψ (x - c l)
  have hc (l : Fin d → ℤ) : ContDiff ℝ 1 (χ l) :=
    (hψ.1.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hχ (l : Fin d → ℤ) : pairingTestSize m (χ l) ≤ ENNReal.ofReal Cψ := by
    rw [localBlock_pairingTestSize_translate m ψ (hψ.1.of_le (by simp)) (c l)]
    have hbump := hψ.2.2.2.2.2
    simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hbump
  have hV : Qt ⊆ V := by
    rw [show Qt = openCube z ((3 : ℝ) ^ (m + h)) from rfl, Classical.openCube_eq_supBall _ hL]
    rw [show V = openCube z ((3 : ℝ) ^ (m + h + 1)) from rfl,
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (by
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) (m + h) 1, zpow_one]
      linarith only [hL])
  change localPairingScore (m + h) β ν st z _ ≤ _
  rw [localPairingScore_eq_iSup_ambient]
  refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
  let f (x : Vec d) := φ.1 x * vecDot (u.1.1.grad x) (v.1.1.grad x)
  have hφsize : ∀ x, |φ.1 x| ≤ 1 := by
    intro x
    have hh := (le_iSup (fun x => ENNReal.ofReal |φ.1 x|) x).trans
      ((le_add_right le_rfl).trans φ.2.2.2.2)
    exact ENNReal.ofReal_le_one.mp hh
  have hf : IntegrableOn f Qt :=
    (integrableOn_vecDot_of_memVectorL2 u.1.1.grad_memVectorL2 v.1.1.grad_memVectorL2
      |>.mono_set hV).bdd_mul φ.2.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hφsize x)
  obtain ⟨T, hT, hI⟩ := localBlock_partitionIntegral m Cψ ψ hψ z hL f hf
  have hTS : T = S := Finset.ext fun l => (hT l).trans (hS l).symm
  subst T
  have hfI : Qt.indicator f = f := by
    funext x
    by_cases hx : x ∈ Qt
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx]
      have hφ0 : φ.1 x = 0 := by
        by_contra hn
        exact hx (φ.2.2.2.1 (subset_tsupport _ hn))
      simp [f, hφ0]
  rw [hfI] at hI
  let I (l : Fin d → ℤ) := ∫ x in openCube (c l) a,
    (χ l x * φ.1 x) * vecDot (u.1.1.grad x) (v.1.1.grad x)
  have hI' : (∫ x in Qt, f x) = ∑ l ∈ S, I l := by
    rw [hI]
    apply Finset.sum_congr rfl
    intro l _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp only [χ, I, f]; ring
  have hbound (l : Fin d → ℤ) (hl : l ∈ S) :
      |ν.1 * q⁻¹ * I l| ≤ max Cψ 0 * s * B ^ 2 *
        (localPairingRandomScore hP Creg m ν (c l) ω.1).toReal := by
    have hsub : openCube (c l) ((3 : ℝ) ^ (m + 1)) ⊆ V := by
      have hsize : a * 2 ≤ (3 : ℝ) ^ (m + h) := by
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        exact mul_le_mul_of_nonneg_left ((by norm_num : (2 : ℝ) ≤ 3).trans
          (by simpa only [zpow_one] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hh)) ha.le
      have h := localBlock_fineParent_subset ha hsize ((hS l).mp hl)
      simpa only [a, V, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one,
        mul_comm (3 : ℝ)] using h
    let ψφ : Vec d → ℝ := χ l * φ.1
    have hsize : pairingTestSize m ψφ ≤ ENNReal.ofReal Cψ := by
      refine (localBlock_pairingTestSize_mul m _ _ (hc l) φ.2.1).trans ?_
      calc
        _ ≤ ENNReal.ofReal Cψ * 1 := mul_le_mul' (hχ l)
          (localBlock_pairingTestSize_le_one (by omega : m ≤ m + h) φ.2)
        _ = _ := mul_one _
    have hcompact : HasCompactSupport ψφ := HasCompactSupport.mul_left φ.2.2.1
    have hsupp : tsupport ψφ ⊆ openCube (c l) a :=
      (tsupport_mul_subset_left (f := χ l) (g := φ.1)).trans (localBlock_translateBump_support m Cψ ψ hψ (c l))
    have hpiece := hpair hP hγ ν Creg m h (by omega) z (c l) ω
      hβ₀ hβ₁ hβγ hscale hcomp hsub u.1.1 v.1.1 u.1.2 v.1.2 u.2 v.2 ψφ
      ((hc l).mul φ.2.1) hcompact hsupp
    have hvol : (volume (openCube (c l) a)).toReal = q := by
      dsimp [q]
      rw [Classical.volume_openCube_side (c l) ha, Classical.volume_openCube_side z ha]
    rw [hvol] at hpiece
    have hsz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsize
    rw [ENNReal.toReal_ofReal'] at hsz
    obtain ⟨hg₀, hg₁⟩ := hG l hl
    have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
    exact hpiece.trans (localBlock_bound_three_multipliers hs.le hB hsz hg₀ hg₁)

  change ν.1 / st * |t⁻¹ * ∫ x in Qt, f x| ≤ _
  rw [hI', abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    _ = (q / t / st) * |∑ l ∈ S, ν.1 * q⁻¹ * I l| := by
      rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (mul_nonneg ν.2.le (inv_nonneg.mpr hq.le))]
      have hs : 0 < st := (effectiveDiffusivity P hP (m + h) ν).2
      field_simp
    _ ≤ (q / t / st) * ∑ l ∈ S, |ν.1 * q⁻¹ * I l| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by
        have hs : 0 < st := (effectiveDiffusivity P hP (m + h) ν).2
        positivity)
    _ ≤ _ := by
      have hs : 0 < st := (effectiveDiffusivity P hP (m + h) ν).2
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)).trans_eq ?_
      rw [← Finset.mul_sum]
      dsimp only [c]
      ring

end SpontaneousStochasticity.LocalBlock
