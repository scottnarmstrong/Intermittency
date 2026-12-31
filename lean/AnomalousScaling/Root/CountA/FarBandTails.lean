module

public import AnomalousScaling.Root.CountA.BandMaximum
public import AnomalousScaling.Prelim.Count.Count
import AnomalousScaling.Root.CountA.Regions
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Tactic.Linarith

/-!
# Tails of the two outside counts

The preliminary count bound gives the tails in
`sections/07-root.tex:409–417` for the far count and the maximum
of the band count.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_roundedSite_mem_cover {d : ℕ} {l j : ℤ} {x z : Vec d}
    (hj : l + 1 ≤ j) (hz : z ∈ cube x j) :
    ((3 : ℝ) ^ (l + 1) • fun a ↦ (⌊z a / (3 : ℝ) ^ (l + 1) + 1 / 2⌋ : ℝ)) ∈
      cube x (j + 1) := by
  let z' := (3 : ℝ) ^ (l + 1) • fun a ↦ (⌊z a / (3 : ℝ) ^ (l + 1) + 1 / 2⌋ : ℝ)
  have he : z' = pathCentre {l} (l + 2) z := by
    have hh : ({l} : Finset ℤ).filter (fun t ↦ t + 2 ≤ l + 2) = {l} := by simp
    unfold pathCentre
    simp only [hh, Finset.singleton_nonempty, dite_eq_left, Finset.max'_singleton]
    rfl
  have hn : ‖z' - z‖ ≤ (3 : ℝ) ^ (l + 1) / 2 := by
    rw [he]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦
      abs_pathCentre_sub_le {l} (l + 2) z a |>.trans_eq (by congr 2; omega)
  rw [mem_cube_iff_norm_sub_lt] at hz ⊢
  have hscale : (3 : ℝ) ^ (j + 1) = (3 : ℝ) ^ j * 3 := zpow_add_one₀ (three_ne_zero' ℝ) j
  have hpow : (3 : ℝ) ^ (l + 1) ≤ (3 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) hj
  change ‖z' - x‖ < _
  have htri := norm_sub_le_norm_sub_add_norm_sub z' z x
  rw [hscale]
  linarith only [hn, hz, htri, hpow, zpow_pos (three_pos : (0 : ℝ) < 3) j]

/-- Exponential tails for the far count and the band maximum, uniform in
the marked scales, with common parameters enlarged to include both. -/
theorem exists_countA_far_band_tails (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ Cfar δ : ℝ}
    (hc : 0 < cstar) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 4) (hCf : 1 ≤ Cfar)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∃ K : ℕ,
      ∀ M : ABKModel d, IsShellModel M M.gamma cstar → IsRotationInvariant M → M.gamma ≤ γ₀ →
      ∀ {h : ℕ}, 8 ≤ h → ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₁.scale ∈ T → V₁.scale + 2 ≤ V₀.scale →
      ∀ {c₀ : ℤ}, V₀.scale ≤ c₀ →
      let g := V₀.scale - V₁.scale
      C * M.gamma * (g : ℝ) ≤ 1 / 2 →
      let F := fun ω ↦ badScaleCount M.nu (sigmaBar M) T (V₀.rot : Mat d) ω V₁.scale c₀
        (matVecMul (V₀.rot : Mat d) ⁻¹' V₀.nbhd (rhoC d) \
          matVecMul (V₁.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d)) δ (countThreshold ε₀ h T V₀.scale)
      let B := countA_bandMaximum M.nu (sigmaBar M) T V₀ V₁ c₀ (ε₀ / (2 * Cfar))
      (∀ᵐ ω ∂M.P.toMeasure, F ω ≠ ∞ ∧ B ω ≠ ∞) ∧
      ∀ t : ℝ, 0 ≤ t →
        let bound := ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℤ) * (g + K)) *
          Real.exp (-t / (C * M.gamma)))
        M.P.toMeasure {ω | ENNReal.ofReal t < F ω} ≤ bound ∧
        M.P.toMeasure {ω | ENNReal.ofReal t < B ω} ≤ bound := by
  have hCf₀ := zero_lt_one.trans_le hCf
  let εf := ε₀ / (2 * Cfar)
  have hεf : εf ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
    refine ⟨by dsimp only [εf]; positivity, ?_⟩
    rw [show εf = ε₀ / (2 * Cfar) from rfl, div_le_iff₀ (by positivity)]
    linarith only [hε', hCf]
  obtain ⟨Cf, γf, hCf', hγf, hf⟩ := pre_count d hd cstar ε₀ hc
    ⟨hε, hε'.trans (by norm_num)⟩
  obtain ⟨Cb, γb, hCb, hγb, hb⟩ := pre_count d hd cstar εf hc hεf
  obtain ⟨K, hK⟩ := exists_countA_parent_cover d
  let C := max Cf (2 * Cb)
  let γ₀ := min (min γf γb) (min (δ / Cf) Cb⁻¹)
  have hC : 1 ≤ C := hCf'.trans (le_max_left ..)
  have hCfpos := zero_lt_one.trans_le hCf'
  have hCbpos := zero_lt_one.trans_le hCb
  have hCbC : Cb ≤ C := (by linarith only [hCb] : Cb ≤ 2 * Cb).trans (le_max_right ..)
  refine ⟨C, γ₀, hC, lt_min (lt_min hγf hγb)
    (lt_min (div_pos hδ hCfpos) (inv_pos.2 hCbpos)), K + 1, ?_⟩
  intro M hM hrot hMγ h hh T hT V₀ V₁ hR hT₁ hs c₀ hc₀ g hsmall F B
  have hγ := M.shellPrefix.gamma_pos
  let j := V₀.scale + (K : ℤ) + 1
  let Z := cube V₀.centre j
  let P := matVecMul (V₀.rot : Mat d) ⁻¹' V₀.nbhd (rhoC d)
  let Q := matVecMul (V₁.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d)
  have hP (z : Vec d) (hz : z ∈ P) : z ∈ cube V₀.centre (V₀.scale + K) :=
    (hK V₀).2 (V₀.nbhd_mono (by linarith) hz)
  have hZ : P \ Q ⊆ Z := by
    intro z hz
    have h := hP z hz.1
    rw [mem_cube_iff_norm_sub_lt] at h
    change z ∈ cube V₀.centre j
    rw [mem_cube_iff_norm_sub_lt]
    exact h.trans_le (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [j]; omega)) two_pos.le)
  have hZ' (z : Vec d) (hz : z ∈ P) :
      ((3 : ℝ) ^ (V₁.scale + 1) • fun a ↦ (⌊z a / (3 : ℝ) ^ (V₁.scale + 1) + 1 / 2⌋ : ℝ)) ∈ Z :=
    countA_roundedSite_mem_cover (by omega) (hP z hz)
  have hγf' := hMγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγb' := hMγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγδ := hMγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγCb := hMγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfδ : Cf * M.gamma ≤ δ := (le_div_iff₀' hCfpos).1 hγδ
  have hbδ : Cb * M.gamma ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hCbpos, one_div]
    exact hγCb
  have hf' := (hf M.gamma M hM hrot hγf' T (V₀.rot : Mat d) V₀.rot.2).2 V₁.scale j c₀
    (by dsimp only [j]; omega) (by omega) V₀.centre (P \ Q) hZ δ ⟨hfδ, hδ'⟩
    (countThreshold ε₀ h T V₀.scale) (fun i _ ↦ (countThreshold_bounds hε.le hh hT _ i).1)
  have hb' := (hb M.gamma M hM hrot hγb' T (V₁.rot : Mat d) V₁.rot.2).2 V₀.scale j c₀
    (by dsimp only [j]; omega) hc₀ V₀.centre Z subset_rfl (Cb * M.gamma) ⟨le_rfl, hbδ⟩
    (fun _ ↦ εf) (fun _ _ ↦ le_rfl)
  let X := fun ω ↦ badScaleCount M.nu (sigmaBar M) T (V₁.rot : Mat d) ω V₀.scale c₀ Z
    (Cb * M.gamma) (fun _ ↦ εf)
  have hsmall' : Cb * M.gamma * ((V₀.scale : ℝ) - (V₁.scale + 2 : ℤ) + 1) ≤ 1 / 2 := by
    have hg₀ : 0 ≤ (g : ℝ) := by dsimp only [g]; exact_mod_cast (show 0 ≤ V₀.scale - V₁.scale by omega)
    have hCG := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbC hγ.le) hg₀
    have hLen : (V₀.scale : ℝ) - (V₁.scale + 2 : ℤ) + 1 ≤ (g : ℝ) := by
      dsimp only [g]
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_left hLen (by positivity)).trans (hCG.trans hsmall)
  have hBX (ω : ℤ → ShellField d) : B ω ≤ 2 * X ω :=
    countA_bandMaximum_le_badScaleCount M.nu_pos _ (fun i ↦ (Annealed.sigmaBar M i).2)
      T hT₁ c₀ hs hZ' hsmall' ω
  refine ⟨?_, ?_⟩
  · filter_upwards [hf'.2.1, hb'.2.1] with ω hω hω'
    exact ⟨hω, ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hω') (hBX ω)⟩
  · intro t ht
    have hpow : (3 : ℝ) ^ ((d : ℤ) * (j - V₀.scale)) ≤
        (3 : ℝ) ^ ((d : ℤ) * (g + (K + 1 : ℕ))) := by
      refine zpow_le_zpow_right₀ (by norm_num) (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg d))
      dsimp only [j, g]
      omega
    have heq : j - V₁.scale = g + (K + 1 : ℕ) := by dsimp only [j, g]; omega
    constructor
    · refine (hf'.1 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [heq]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (zpow_nonneg zero_le_three _))
        (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
      simp only [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left ht (mul_pos hCfpos hγ)
        (mul_le_mul_of_nonneg_right (le_max_left ..) hγ.le))
    · have hset : {ω | ENNReal.ofReal t < B ω} ⊆ {ω | ENNReal.ofReal (t / 2) < X ω} := by
        intro ω hω
        change ENNReal.ofReal (t / 2) < X ω
        refine lt_of_not_ge fun h ↦ hω.not_ge ((hBX ω).trans ?_)
        refine (mul_le_mul_right h _).trans_eq ?_
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
      refine ((measure_mono hset).trans (hb'.1 _ (by positivity))).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul (mul_le_mul hCbC hpow (zpow_nonneg zero_le_three _) (zero_le_one.trans hC))
        (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
      rw [show -(t / 2) / (Cb * M.gamma) = -t / ((2 * Cb) * M.gamma) by ring]
      simp only [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left ht (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right ..) hγ.le))

end AnomalousScaling.Root
