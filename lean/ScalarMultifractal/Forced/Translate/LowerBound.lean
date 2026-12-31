module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Exponents.Projections.Face
import ScalarMultifractal.BrownianTree.Block
import ScalarMultifractal.Forced.LowerEvent.Main
import ScalarMultifractal.Forced.Translate.Resolvent

/-!
# The lower bound for the forced scalar on every cube (Lemma 13.5(a))

Source: `sections/14-forced.tex:120-126, 134-158`. `viscousResolvent_lowerBound` is for the cubes
with centres in `3^{m'} ℤ^d`. Here the centre `x_U` of `U = x_U + □_{m'}` is any point of `ℝ^d`, in
particular any point of `3^{m'-2} ℤ^d` as printed: the event for `U` is the event for `□_{m'}` at
the sample translated by `x_U`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Pointwise

namespace ScalarMultifractal.Forced

/-- **Lemma 13.5(a) (lower bound for the forced scalar), on the cubes `U = x + □_{m'}`, `x ∈ ℝ^d`.**
The constants depend only on `d, c_*, κ`; the threshold `k₁` only on these and on `γ, m', η, λ` and
the bounds `cf ≥ ‖f‖_∞`, `c2 ≥ ‖f‖₂`. For `k₁ ≤ k ≤ m' - n - k_in` there is an event `G`, the same
for all such `f`, with `P[Gᶜ] ≤ C₁ e^{-c₀ k}`, on which `∫_U ν|∇θ^ν|² ≥ η` implies (e.fo.low) for
the cells `x + 3^n z + □_n` of `U`. -/
theorem viscousResolvent_lowerBound_translate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ c₂ C₁ C₆ γ0 : ℝ) (k₀ : ℕ), 0 < cflat ∧ 0 < c₀ ∧ 0 < c₂ ∧ 1 ≤ C₁ ∧ 1 ≤ C₆ ∧
      0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ (m' : ℤ) (η lam cf c2 : ℝ), 0 < η → 0 < lam →
    ∃ k₁ : ℕ, k₀ ≤ k₁ ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    let kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / blockLength κ γ → ∀ (x : Vec d)
      (k : ℤ) (_ : (k₁ : ℤ) ≤ k) (_ : k ≤ m' - n - kin) (hkn : n + 2 ≤ m' - k + 2),
    ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
      ∀ ω ∈ G, ∀ (hω : ω ∈ OmegaReg d γ) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
        (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        (∀ᵐ y, |f y| ≤ cf) → ‖f‖ ≤ c2 →
        isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ⟨M.nu, M.nu_pos⟩ lam f u →
        η ≤ (∫ y in cube x m', M.nu * ‖u.2 y‖ ^ 2) →
        ∀ e' : Vec d, vecNorm e' = 1 →
        ENNReal.ofReal (c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2)) *
            structureFn M e' p (m' - k + 2) n hkn ≤
          ENNReal.ofReal (cellAvg (cellIndex d n m') fun z ↦
            vecNorm (volumeAverageVec (cube (x + latticePt n z) n) fun y ↦ WithLp.ofLp (u.2 y)) ^
              p) := by
  obtain ⟨cflat, c₀, c₂, C₁, C₆, γ0, k₀, hcf, hc₀, hc₂, hC₁, hC₆, hγ0, hγ0', H⟩ :=
    viscousResolvent_lowerBound d hd cstar hcstar κ hκ
  refine ⟨cflat, c₀, c₂, C₁, C₆, γ0, k₀, hcf, hc₀, hc₂, hC₁, hC₆, hγ0, hγ0', ?_⟩
  intro γ hγ hγγ m' η lam cf c2 hη hlam
  obtain ⟨k₁, hk₁, H⟩ := H γ hγ hγγ m' η lam cf c2 hη hlam
  refine ⟨k₁, hk₁, ?_⟩
  intro M hM hR p hp hpc kin n hn x k hk hkmax hkn
  obtain ⟨G, hG, HG⟩ := H M hM hR p hp hpc n hn 0 k hk hkmax hkn
  have hT := BrownianTree.measurePreserving_translateSequence M hR x
  refine ⟨ShellField.translateSequence x ⁻¹' G, ?_, fun ω hωG hω f u hf hf2 hu hηu e' he' ↦ ?_⟩
  · refine (Measure.le_map_apply hT.measurable.aemeasurable Gᶜ).trans ?_
    rwa [hT.map_eq]
  · obtain ⟨f', u', hf', hfn, -, hu2, hu'⟩ := exists_viscousResolvent_translate x hu
    have hq := measurePreserving_add_right (volume : Measure (Vec d)) x
    have h0 : latticePt m' (0 : Fin d → ℤ) = (0 : Vec d) := by
      ext i; simp [latticePt]
    have hcube (c : Vec d) (l : ℤ) : cube (x + c) l = x +ᵥ cube c l := (vadd_vadd x c _).symm
    have hfb : ∀ᵐ y, |f' y| ≤ cf := by
      filter_upwards [hf', hq.quasiMeasurePreserving.ae hf] with y h1 h2
      rwa [h1]
    have hen : ∫ y in cube x m', M.nu * ‖u.2 y‖ ^ 2 = ∫ y in cube 0 m', M.nu * ‖u'.2 y‖ ^ 2 := by
      rw [← add_zero x, hcube, ← Set.image_vadd]
      refine ((measurePreserving_add_left volume x).setIntegral_image_emb
        (measurableEmbedding_addLeft x) _ _).trans
        (integral_congr_ae (ae_restrict_of_ae (hu2.mono fun y hy ↦ ?_)))
      simp only [hy, add_comm x y]
    have hav (c : Vec d) : (volumeAverageVec (cube (x + c) n) fun y ↦ WithLp.ofLp (u.2 y)) =
        volumeAverageVec (cube c n) fun y ↦ WithLp.ofLp (u'.2 y) := by
      funext i
      rw [volumeAverageVec, hcube, volumeAverage_vadd, volumeAverageVec, volumeAverage,
        volumeAverage]
      refine congrArg _ (integral_congr_ae (ae_restrict_of_ae (hu2.mono fun y hy ↦ ?_)))
      simp only [hy, add_comm x y]
    have h := HG _ hωG (Gauge.translateOmegaReg x ⟨ω, hω⟩).2 f' u' hfb (hfn.trans_le hf2) hu'
      (by rwa [h0, ← hen]) e' he'
    simp only [hav]
    rw [h0] at h
    have hidx : {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) m'} = cellIndex d n m' := by
      ext z
      simp only [cube, zero_vadd]
      rfl
    rwa [hidx] at h

end ScalarMultifractal.Forced
