module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Increment.Recurrence.ObservableMeans
import AnomalousScaling.Ext.Increment.Recurrence.RobustInduction
import AnomalousScaling.Ext.Increment.Recurrence.TreeInputs
import AnomalousScaling.Ext.Increment.Tree.Leaf
import AnomalousScaling.Ext.Increment.Tree.Pair
import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# The robust moments of the increment observable

AZ, Lemma 14.17 (`sections/14-increments.tex:219-231`), first part of the proof:
`E S'°_{(I,0,l)}(a_l) ≤ 𝒟(l)`, and, at a residue where `𝒟` is almost monotone up to `b`,
`𝖬'_a ≤ C^p 𝒟(m_b)` for all `a ≤ b`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

/-- **`(e.inc.affine)`**: `E S'°_{(I,0,l)}(a_l) ≤ 𝒟(l)`. -/
theorem lintegral_increment_obsAffine_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) {n : ℤ}
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p) {l : ℤ} (hl : n + 2 ≤ l) :
    ∫⁻ ω, obsAffine (incrementObservable n ϑ r e' p) (baseWindow d l) (coeffField M.nu l ω)
      ∂M.P.toMeasure ≤ incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ := by
  refine lintegral_mono fun ω ↦ iSup_le fun ha ↦ iSup₂_le fun ξ hξ ↦ ?_
  have hz : (baseWindow d l).centre = latticePt n (0 : Fin d → ℤ) := by
    funext i
    simp [baseWindow, latticePt]
  have hvec (y z' : Fin d → ℤ) (h : z' = y) (hy : y - 0 ∈ cellIndex d n (l - 2))
      (hz' : z' - 0 ∈ cellIndex d n (l - 2)) :
      incrementVector M.nu_pos n l hl 0 z' hz' ϑ r hr e' he' ω =
        incrementVector M.nu_pos n l hl 0 y hy ϑ r hr e' he' ω := by
    subst h
    rfl
  refine (incrementObservable_solution_le (V := baseWindow d l) hd M.nu_pos rfl hz hl ϑ hr he'
    (zero_le_two.trans hp) ω ha hξ).trans_eq (congrArg ENNReal.ofReal ?_)
  refine congrArg (cellAvg (cellIndex d n (l - 2))) (funext fun y ↦ ?_)
  exact congrArg (fun v ↦ vecNorm v ^ p) (hvec y.1 (0 + y.1) (zero_add _) _ _)

/-- `p ≤ c / (γ h³)` in the range, as `(pγh³)² = (p²γh)(γh⁵)`. -/
private theorem order_le_div {γ p c' h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hc' : 0 < c')
    (h1 : p ^ 2 * γ * h ≤ 1) (h2 : γ * h ^ 5 ≤ c' ^ 2) : p ≤ c' / (γ * h ^ 3) := by
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ hc'.le
  calc
    (p * (γ * h ^ 3)) ^ 2 = (p ^ 2 * γ * h) * (γ * h ^ 5) := by ring
    _ ≤ 1 * c' ^ 2 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- **The robust moments** (AZ, proof of Lemma 14.17): the base moments hold for `𝒞'`, and
`𝖬'_a ≤ C^p 𝒟(m_b)` for `a ≤ b` when `𝒟` is almost monotone up to the scale `m_b` and
`𝒟(L₀) ≥ 1/2`. -/
theorem exists_increment_robustMax_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Cb ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
    ∀ cT ∈ Set.Ioc 0 cb, ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (res : ℕ), res < h →
    ∀ (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
      {e' : Vec d} (he' : vecNorm e' = 1),
    let D := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ObservableBase M (incrementObservable n ϑ r e' p) n h p (thetaOne cT cstar γ h) Cb ∧
    (ENNReal.ofReal (1 / 2) ≤ D ⟨n + 2, le_rfl⟩ →
      ∀ (b : ℕ) (hb : n + 2 ≤ residueScale n h res b),
      D ⟨n + 2, le_rfl⟩ ≤ 2 * D ⟨_, hb⟩ →
      (∀ (a : ℕ) (ha : n + 2 ≤ residueScale n h res a), a ≤ b → D ⟨_, ha⟩ ≤ 2 * D ⟨_, hb⟩) →
      ∀ a : ℤ, a ≤ b →
        obsRobustMax M (incrementObservable n ϑ r e' p) γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb)
          n h res p a ≤ ENNReal.ofReal C ^ p * D ⟨_, hb⟩) := by
  obtain ⟨Csl, hCsl, cb, hcb, HL⟩ := observable_leaf d hd hcstar
  obtain ⟨Cb, hCb, cB, hcB, HB⟩ := exists_increment_observableBase d hd cstar hcstar
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  set K : ℝ := 3 ^ Cb * Cb with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (zero_le_one.trans hCb)) hCb
  set A : ℝ := chiConstant d * Csl with hA
  have hA0 : 0 ≤ A := mul_nonneg hχ (zero_le_one.trans hCsl)
  refine ⟨Cb, hCb, 2 * (4 * K + 2 * A), by linarith only [hK1, hA0], cb, hcb, ?_⟩
  intro κ hκ cT hcT
  obtain ⟨c₀, hc₀, HL⟩ := HL hCb hκ cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γL, hγL, HL⟩ := HL c hc
  obtain ⟨γh, hγh, -, Hh⟩ := Range.exists_block_length_threshold hκ.1 1
    (a := 1) one_pos 5 (c' := cB ^ 2) (by positivity)
  refine ⟨min γL (min γh cB), ⟨lt_min hγL.1 (lt_min hγh hcB), (min_le_left ..).trans hγL.2⟩, ?_⟩
  intro γ p hp M hM hrot h hh n res hres ϑ r hr e' he' D
  obtain ⟨hγ, hγle, hp2, hpr⟩ := hp
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨hh1, hh5⟩ := Hh γ hγ (hγle.trans ((min_le_right ..).trans (min_le_left ..))) h hh
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hpow : p ^ 2 * γ * h ≤ 1 := by
    obtain ⟨-, -, h2, -⟩ := Proof.recurrence_blockLength_range hκ.1 hc.1 (hc.2.trans hc₀.2)
      ((min_le_left ..).trans hγL.2) (⟨hγ, hγle, hp2, hpr⟩ : (γ, p) ∈ admissibleRange κ c _)
    rw [← hh, Int.toNat_natCast] at h2
    exact h2.trans (pow_le_one₀ hc.1.le (hc.2.trans hc₀.2))
  have hpc : p ≤ cB / (γ * (h : ℝ) ^ 3) :=
    order_le_div hγ hh0 hcB hpow (by simpa [Real.rpow_ofNat] using hh5)
  have hbase := HB κ hκ.1 γ M hM hrot (hγle.trans ((min_le_right ..).trans (min_le_right ..)))
    h hh p hp1 hpc cT hcT.1 (hcT.2.trans hcb.2) n ϑ r hr e' he'
  refine ⟨hbase, fun hD₀ b hb hDb hmono a hab ↦ ?_⟩
  -- the profile as a function on all scales
  let 𝒟 : ℤ → ℝ≥0∞ := fun l ↦ if hl : n + 2 ≤ l then D ⟨l, hl⟩ else 0
  have h𝒟 {l : ℤ} (hl : n + 2 ≤ l) : 𝒟 l = D ⟨l, hl⟩ := dite_eq_left hl
  have hleaf := HL ⟨hγ, hγle.trans (min_le_left ..), hp1, hpr⟩ M hM hrot h hh n res hres
    (incrementObservable n ϑ r e' p) (isWindowObservable_increment hd ϑ hr he' hp1) hbase 𝒟
    fun l hl ↦ (h𝒟 hl).symm ▸ lintegral_increment_obsAffine_le hd M ϑ hr he' hp2 hl
  set B : ℝ≥0∞ := 2 * D ⟨_, hb⟩ with hB
  have hBhalf : 2⁻¹ ≤ B := by
    refine le_trans (le_of_eq ?_) (hD₀.trans hDb)
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hx (a' : ℤ) (h0 : 0 ≤ a') (hab' : a' < b) : 𝒟 (residueScale n h res a') ≤ B := by
    lift a' to ℕ using h0
    have hge : n + 2 ≤ residueScale n h res a' := by
      unfold residueScale
      have : (0 : ℤ) ≤ (a' : ℤ) * h := by positivity
      omega
    rw [h𝒟 hge]
    exact hmono a' hge (by omega)
  have key := robustMax_le_of_leaf (K := ENNReal.ofReal K) (A := ENNReal.ofReal A) (b := b)
    (R := fun a ↦ obsRobustMean M (incrementObservable n ϑ r e' p) γ (thetaOne cT cstar γ h)
      (residueScale n h res a)) (x := fun a ↦ 𝒟 (residueScale n h res a)) hp1 hBhalf hx
    (fun a' h1 _ ↦ hleaf a' h1) hab
  refine (show obsRobustMax _ _ _ _ _ _ _ _ _ _ ≤ _ from key).trans ?_
  have h2 : (2 : ℝ≥0∞) ≤ 2 ^ p := by
    conv_lhs => rw [← ENNReal.rpow_one 2]
    exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two hp1
  have hC : ENNReal.ofReal (2 * (4 * K + 2 * A)) =
      2 * (4 * ENNReal.ofReal K + 2 * ENNReal.ofReal A) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  rw [hC, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hB, mul_left_comm, mul_assoc, mul_left_comm (2 ^ p)]
  exact (mul_left_comm _ _ _).trans_le (mul_le_mul_right (mul_le_mul_left h2 _) _)

end AnomalousScaling
